import {
  findMatchingBrace,
  parseAlliumBlocks,
  parseAlliumDocument,
} from "./parser";
import { parseAllium } from "./wasm-ast";
import type { WasmDiagnostic } from "./wasm-ast";

export type FindingSeverity = "error" | "warning" | "info";
export type DiagnosticsMode = "strict" | "relaxed";

export interface Finding {
  code: string;
  message: string;
  severity: FindingSeverity;
  start: { line: number; character: number };
  end: { line: number; character: number };
}

export interface AnalyzeOptions {
  mode?: DiagnosticsMode;
}

export function analyzeAllium(
  text: string,
  options: AnalyzeOptions = {},
): Finding[] {
  const findings: Finding[] = [];
  const lineStarts = buildLineStarts(text);
  const { blocks: astBlocks, diagnostics: parseDiagnostics } =
    parseAlliumDocument(text);

  findings.push(...parseDiagnosticsToFindings(parseDiagnostics, lineStarts));

  // Comment- and string-aware view of the source. The regex lanes below run
  // over raw text with no lexer context, so without this they match
  // keyword-shaped text inside comments or string literals that the Rust front
  // end never reads as code (issue #28). Masking blanks comment/string content
  // to spaces while preserving length, byte offsets, and line breaks, so every
  // finding offset still maps back to the original source. Block bodies are
  // re-sliced from the masked text for the same reason. Raw `text` is kept only
  // for the two consumers that deliberately read comment/string content:
  // `findDeferredLocationHints` (the `-- see:` / quoted-path hint) and
  // `applySuppressions` (the `-- allium-ignore` directive).
  const maskedText = maskCommentsAndStrings(text);
  const blocks = astBlocks.map((block) => ({
    ...block,
    body: maskedText.slice(block.bodyStartOffset, block.endOffset),
  }));

  const ruleBlocks = blocks.filter((block) => block.kind === "rule");
  for (const block of ruleBlocks) {
    const hasWhen = /^\s*when\s*:/m.test(block.body);
    const hasEnsures = /^\s*ensures\s*:/m.test(block.body);

    if (!hasWhen) {
      findings.push(
        rangeFinding(
          lineStarts,
          block.nameStartOffset,
          block.nameStartOffset + block.name.length,
          "allium.rule.missingWhen",
          `Rule '${block.name}' must define a 'when:' trigger.`,
          "error",
        ),
      );
    }

    if (!hasEnsures) {
      findings.push(
        rangeFinding(
          lineStarts,
          block.endOffset,
          block.endOffset + 1,
          "allium.rule.missingEnsures",
          `Rule '${block.name}' should include at least one 'ensures:' clause.`,
          "error",
        ),
      );
    }

    const whenMatch = block.body.match(/^\s*when\s*:\s*(.+)$/m);
    const hasRequires = /^\s*requires\s*:/m.test(block.body);
    if (whenMatch && isTemporalWhenClause(whenMatch[1]) && !hasRequires) {
      const lineOffset =
        block.bodyStartOffset + block.body.indexOf(whenMatch[0]);
      findings.push(
        rangeFinding(
          lineStarts,
          lineOffset,
          lineOffset + whenMatch[0].length,
          "allium.temporal.missingGuard",
          "Temporal trigger should include a 'requires:' guard to avoid re-firing.",
          "warning",
        ),
      );
    }

    const letNames = new Set<string>();
    const letRegex = /^\s*let\s+([A-Za-z_][A-Za-z0-9_]*)\s*=/gm;
    for (
      let match = letRegex.exec(block.body);
      match;
      match = letRegex.exec(block.body)
    ) {
      const name = match[1];
      if (letNames.has(name)) {
        const offset = block.bodyStartOffset + match.index;
        findings.push(
          rangeFinding(
            lineStarts,
            offset,
            offset + match[0].length,
            "allium.let.duplicateBinding",
            `Binding '${name}' is declared more than once in rule '${block.name}'.`,
            "error",
          ),
        );
      }
      letNames.add(name);
    }
  }
  findings.push(...findInvalidTriggerIssues(lineStarts, blocks));
  findings.push(...findContractSignatureTypeIssues(text, lineStarts));
  findings.push(...findListLiteralHomogeneityIssues(text, lineStarts));
  findings.push(...findDefaultFieldSchemaIssues(text, lineStarts));
  findings.push(...findCreatedFieldNameIssues(text, lineStarts));
  findings.push(...findFieldNavigationIssues(text, lineStarts));

  findings.push(...findDuplicateConfigKeys(maskedText, lineStarts, blocks));
  findings.push(...findDuplicateDefaultNames(maskedText, lineStarts));
  findings.push(
    ...findDefaultTypeReferenceIssues(maskedText, lineStarts, blocks),
  );
  findings.push(...findConfigParameterShapeIssues(lineStarts, blocks));
  findings.push(
    ...findUndefinedConfigReferences(maskedText, lineStarts, blocks),
  );
  findings.push(
    ...findUndefinedExternalConfigReferences(maskedText, lineStarts, blocks),
  );
  findings.push(
    ...findUndefinedStatusAssignments(maskedText, lineStarts, blocks),
  );
  findings.push(...findStatusStateMachineIssues(maskedText, lineStarts, blocks));
  findings.push(...findEnumDeclarationIssues(lineStarts, blocks));
  findings.push(...findSumTypeIssues(maskedText, lineStarts));
  findings.push(
    ...findUnguardedVariantFieldAccessIssues(maskedText, lineStarts, blocks),
  );
  findings.push(...findTypeReferenceIssues(maskedText, lineStarts, blocks));
  findings.push(
    ...findRelationshipReferenceIssues(maskedText, lineStarts, blocks),
  );
  findings.push(...findPluralCollectionIssues(text, lineStarts));
  findings.push(...findRuleTypeReferenceIssues(lineStarts, blocks, maskedText));
  findings.push(
    ...findRuleUndefinedBindingIssues(lineStarts, blocks, maskedText),
  );
  findings.push(...findContextBindingIssues(maskedText, lineStarts, blocks));
  findings.push(...findOpenQuestions(maskedText, lineStarts));
  findings.push(...findSurfaceActorLinkIssues(maskedText, lineStarts, blocks));
  findings.push(...findSurfaceRelatedIssues(lineStarts, blocks));
  findings.push(...findSurfaceBindingUsageIssues(lineStarts, blocks));
  findings.push(
    ...findSurfacePathAndIterationIssues(maskedText, lineStarts, blocks),
  );
  findings.push(
    ...findSurfaceRuleCoverageIssues(maskedText, lineStarts, blocks),
  );
  findings.push(...findSurfaceImpossibleWhenIssues(lineStarts, blocks, text));
  findings.push(...findSurfaceNamedBlockUniquenessIssues(lineStarts, blocks));
  findings.push(
    ...findSurfaceRequiresDeferredHintIssues(lineStarts, blocks, maskedText),
  );
  findings.push(
    ...findSurfaceProvidesTriggerIssues(lineStarts, blocks, maskedText),
  );
  findings.push(...findUnusedEntityIssues(maskedText, lineStarts));
  findings.push(...findUnusedNamedDefinitionIssues(maskedText, lineStarts));
  findings.push(...findUnusedFieldIssues(maskedText, lineStarts));
  findings.push(...findUnreachableRuleTriggerIssues(lineStarts, blocks));
  findings.push(...findExternalEntitySourceHints(maskedText, lineStarts, blocks));
  findings.push(...findDeferredLocationHints(text, maskedText, lineStarts));
  findings.push(...findImplicitLambdaIssues(maskedText, lineStarts));
  findings.push(...findNeverFireRuleIssues(lineStarts, blocks, text));
  findings.push(...findDuplicateRuleBehaviourIssues(lineStarts, blocks));
  findings.push(...findExpressionTypeMismatchIssues(lineStarts, blocks));
  findings.push(...findDerivedCircularDependencyIssues(maskedText, lineStarts));

  return applySuppressions(
    applyDiagnosticsMode(findings, options.mode ?? "strict"),
    text,
    lineStarts,
  );
}

/**
 * Run structural checks plus process-level analysis.
 * Returns diagnostics (from check) and process findings separately.
 */
export function analyseAllium(
  text: string,
  options: AnalyzeOptions = {},
): { diagnostics: Finding[]; findings: Finding[] } {
  const diagnostics = analyzeAllium(text, options);
  const lineStarts = buildLineStarts(text);
  const blocks = parseAlliumBlocks(text);
  const findings = [
    ...findProcessCompletenessIssues(text, lineStarts, blocks),
    ...findConflictDetectionIssues(text, lineStarts, blocks),
    ...findInvariantVerificationIssues(text, lineStarts, blocks),
  ];
  return { diagnostics, findings };
}

function applyDiagnosticsMode(
  findings: Finding[],
  mode: DiagnosticsMode,
): Finding[] {
  if (mode === "strict") {
    return findings;
  }

  return findings.flatMap((finding) => {
    if (finding.code === "allium.temporal.missingGuard") {
      return [];
    }
    if (finding.code === "allium.config.undefinedReference") {
      return [{ ...finding, severity: "info" }];
    }
    return [finding];
  });
}

function findOpenQuestions(text: string, lineStarts: number[]): Finding[] {
  const findings: Finding[] = [];
  const pattern = /^\s*open\s+question\s+"[^"]*"/gm;
  for (let match = pattern.exec(text); match; match = pattern.exec(text)) {
    findings.push(
      rangeFinding(
        lineStarts,
        match.index,
        match.index + match[0].length,
        "allium.openQuestion.present",
        "Open question present: specification is likely incomplete.",
        "info",
      ),
    );
  }
  return findings;
}

function findUndefinedConfigReferences(
  text: string,
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const declared = new Set<string>();

  const configBlocks = blocks.filter((block) => block.kind === "config");
  const keyPattern = /^\s*([A-Za-z_][A-Za-z0-9_]*)\s*:/gm;
  for (const block of configBlocks) {
    for (
      let keyMatch = keyPattern.exec(block.body);
      keyMatch;
      keyMatch = keyPattern.exec(block.body)
    ) {
      declared.add(keyMatch[1]);
    }
  }

  const refPattern = /\bconfig\.([A-Za-z_][A-Za-z0-9_]*)\b/g;
  for (
    let match = refPattern.exec(text);
    match;
    match = refPattern.exec(text)
  ) {
    if (isCommentLineAtIndex(text, match.index)) {
      continue;
    }
    const key = match[1];
    if (!declared.has(key)) {
      findings.push(
        rangeFinding(
          lineStarts,
          match.index,
          match.index + match[0].length,
          "allium.config.undefinedReference",
          `Reference '${match[0]}' has no matching declaration in a local config block.`,
          "warning",
        ),
      );
    }
  }

  return findings;
}

function findUndefinedExternalConfigReferences(
  text: string,
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const aliases = new Set(
    blocks
      .filter((block) => block.kind === "use")
      .map((block) => block.alias ?? block.name),
  );
  const pattern =
    /\b([A-Za-z_][A-Za-z0-9_]*)\/config\.([A-Za-z_][A-Za-z0-9_]*)\b/g;

  for (let match = pattern.exec(text); match; match = pattern.exec(text)) {
    if (isCommentLineAtIndex(text, match.index)) {
      continue;
    }
    const alias = match[1];
    if (aliases.has(alias)) {
      continue;
    }
    findings.push(
      rangeFinding(
        lineStarts,
        match.index,
        match.index + match[0].length,
        "allium.config.undefinedExternalReference",
        `External config reference '${match[0]}' uses unknown import alias '${alias}'.`,
        "error",
      ),
    );
  }

  return findings;
}

function findUndefinedStatusAssignments(
  text: string,
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const statusByEntity = collectEntityStatusEnums(text);
  if (statusByEntity.size === 0) {
    return findings;
  }

  const ruleBlocks = blocks.filter((block) => block.kind === "rule");
  for (const rule of ruleBlocks) {
    const whenBindingMatch = rule.body.match(
      /^\s*when\s*:\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([A-Za-z_][A-Za-z0-9_]*)\./m,
    );
    if (!whenBindingMatch) {
      continue;
    }
    const bindingName = whenBindingMatch[1];
    const entityName = whenBindingMatch[2];
    const allowedStatuses = statusByEntity.get(entityName);
    if (!allowedStatuses || allowedStatuses.size === 0) {
      continue;
    }

    const ensuresPattern = new RegExp(
      `^\\s*ensures\\s*:\\s*${escapeRegex(bindingName)}\\.status\\s*=\\s*([a-z_][a-z0-9_]*)\\b`,
      "gm",
    );
    for (
      let match = ensuresPattern.exec(rule.body);
      match;
      match = ensuresPattern.exec(rule.body)
    ) {
      const status = match[1];
      if (allowedStatuses.has(status)) {
        continue;
      }
      const statusOffset =
        rule.bodyStartOffset + match.index + match[0].lastIndexOf(status);
      findings.push(
        rangeFinding(
          lineStarts,
          statusOffset,
          statusOffset + status.length,
          "allium.status.undefinedValue",
          `Status value '${status}' is not declared in ${entityName}.status enum.`,
          "error",
        ),
      );
    }
  }

  return findings;
}

function findStatusStateMachineIssues(
  text: string,
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const statusByEntity = collectEntityStatusEnums(text);
  if (statusByEntity.size === 0) {
    return findings;
  }

  const contextTypes = collectContextBindingTypes(blocks);
  const commandParamTypes = collectCommandParamTypes(blocks, statusByEntity);
  const assignedByEntity = new Map<string, Set<string>>();
  const transitionsByEntity = new Map<string, Map<string, Set<string>>>();
  const assignmentLocations = new Map<string, number>();
  const statusDeclarationOffsets = collectEntityStatusDeclarationOffsets(text);
  const { terminalByEntity, hasTransitions } =
    collectEntityTerminalStatuses(text);

  const fieldEntityTypes = collectFieldEntityTypes(text, statusByEntity);
  const declaredEdges = collectDeclaredEdges(text);
  // Targets a rule assigns with no known start state: such a rule can move
  // the entity from any state, so it witnesses every edge into them.
  const unguardedTargets = new Map<string, Set<string>>();

  const ruleBlocks = blocks.filter((block) => block.kind === "rule");
  for (const rule of ruleBlocks) {
    const bindingTypes = collectRuleBindingTypes(rule.body, contextTypes);
    augmentBindingTypesFromCommands(rule.body, commandParamTypes, bindingTypes);
    const clauseLines = collectRuleClauseLines(rule.body);
    const requiresByBinding = new Map<string, Set<string>>();
    for (const line of clauseLines) {
      if (line.clause !== "requires") {
        continue;
      }
      // Direct: binding.status = value
      const requiresMatch = line.text.match(
        /([a-z_][a-z0-9_]*)\.status\s*=\s*([a-z_][a-z0-9_]*)\b/,
      );
      if (requiresMatch) {
        const binding = requiresMatch[1];
        const status = requiresMatch[2];
        const resolved = resolveBindingEntity(
          binding, status, bindingTypes, statusByEntity,
        );
        if (resolved) {
          const set = requiresByBinding.get(binding) ?? new Set<string>();
          set.add(status);
          requiresByBinding.set(binding, set);
        }
      }
      // Nested: binding.field.status = value
      const nestedMatch = line.text.match(
        /([a-z_][a-z0-9_]*)\.([a-z_][a-z0-9_]*)\.status\s*=\s*([a-z_][a-z0-9_]*)\b/,
      );
      if (nestedMatch) {
        const rootBinding = nestedMatch[1];
        const status = nestedMatch[3];
        const set = requiresByBinding.get(rootBinding) ?? new Set<string>();
        set.add(status);
        requiresByBinding.set(rootBinding, set);
      }
      // Negated: binding.status != value — every other status value of the
      // entity gains an exit edge through this rule.
      const negatedMatch = line.text.match(
        /([a-z_][a-z0-9_]*)\.status\s*!=\s*([a-z_][a-z0-9_]*)\b/,
      );
      if (negatedMatch) {
        const binding = negatedMatch[1];
        const status = negatedMatch[2];
        const resolved = resolveBindingEntity(
          binding, status, bindingTypes, statusByEntity,
        );
        const values = resolved ? statusByEntity.get(resolved) : undefined;
        if (values?.has(status)) {
          const set = requiresByBinding.get(binding) ?? new Set<string>();
          for (const value of values) {
            if (value !== status) {
              set.add(value);
            }
          }
          requiresByBinding.set(binding, set);
        }
      }
    }

    for (const line of clauseLines) {
      if (line.clause !== "ensures") {
        continue;
      }
      // Direct: binding.status = value
      const assignMatch = line.text.match(
        /([a-z_][a-z0-9_]*)\.status\s*=\s*([a-z_][a-z0-9_]*)\b/,
      );
      // Nested: binding.field.status = value
      const nestedAssign = line.text.match(
        /([a-z_][a-z0-9_]*)\.([a-z_][a-z0-9_]*)\.status\s*=\s*([a-z_][a-z0-9_]*)\b/,
      );

      let entityName: string | undefined;
      let binding: string | undefined;
      let target: string | undefined;

      if (nestedAssign) {
        // Nested takes priority (more specific match)
        binding = nestedAssign[1];
        const fieldName = nestedAssign[2];
        target = nestedAssign[3];
        const rootEntity = resolveBindingEntity(
          binding, undefined, bindingTypes, statusByEntity,
        );
        if (rootEntity) {
          entityName = fieldEntityTypes.get(rootEntity)?.get(fieldName);
        }
      } else if (assignMatch) {
        binding = assignMatch[1];
        target = assignMatch[2];
        entityName = resolveBindingEntity(
          binding, target, bindingTypes, statusByEntity,
        );
      }

      if (!entityName || !target || !binding || !statusByEntity.has(entityName)) {
        continue;
      }
      const assigned = assignedByEntity.get(entityName) ?? new Set<string>();
      assigned.add(target);
      assignedByEntity.set(entityName, assigned);
      if (!assignmentLocations.has(`${entityName}:${target}`)) {
        assignmentLocations.set(
          `${entityName}:${target}`,
          rule.bodyStartOffset + line.startOffset + line.text.indexOf(target),
        );
      }

      const sources = requiresByBinding.get(binding);
      if (!sources || sources.size === 0) {
        const unguarded = unguardedTargets.get(entityName) ?? new Set<string>();
        unguarded.add(target);
        unguardedTargets.set(entityName, unguarded);
        continue;
      }
      const entityTransitions =
        transitionsByEntity.get(entityName) ?? new Map<string, Set<string>>();
      for (const source of sources) {
        const to = entityTransitions.get(source) ?? new Set<string>();
        to.add(target);
        entityTransitions.set(source, to);
      }
      transitionsByEntity.set(entityName, entityTransitions);
    }

    // Scan ensures clauses for Entity.created(status: value) calls
    const ensuresLines = clauseLines.filter((l) => l.clause === "ensures");
    const ensuresText = ensuresLines.map((l) => l.text).join("\n");
    const createdCallPattern =
      /([A-Z][A-Za-z0-9_]*)\.created\s*\(/g;
    for (
      let cm = createdCallPattern.exec(ensuresText);
      cm;
      cm = createdCallPattern.exec(ensuresText)
    ) {
      const entityName = cm[1];
      const entityStatuses = statusByEntity.get(entityName);
      if (!entityStatuses) continue;

      // Find the matching closing paren
      const afterOpen = cm.index + cm[0].length;
      let depth = 1;
      let closeIdx = -1;
      for (let i = afterOpen; i < ensuresText.length; i++) {
        if (ensuresText[i] === "(") depth++;
        if (ensuresText[i] === ")") depth--;
        if (depth === 0) {
          closeIdx = i;
          break;
        }
      }
      if (closeIdx < 0) continue;
      const argsText = ensuresText.slice(afterOpen, closeIdx);
      const statusArgMatch = argsText.match(
        /\bstatus\s*:\s*([a-z_][a-z0-9_]*)/,
      );

      if (statusArgMatch) {
        const statusValue = statusArgMatch[1];
        if (entityStatuses.has(statusValue)) {
          const assigned =
            assignedByEntity.get(entityName) ?? new Set<string>();
          assigned.add(statusValue);
          assignedByEntity.set(entityName, assigned);
        } else {
          // Status value not in entity's declared enum
          const createdOffset = findCreatedCallOffset(
            rule, ensuresLines, cm.index, statusArgMatch,
          );
          findings.push(
            rangeFinding(
              lineStarts,
              createdOffset,
              createdOffset + statusValue.length,
              "allium.created.invalidStatus",
              `.created() on entity '${entityName}' sets status to '${statusValue}', which is not a declared status value.`,
              "error",
            ),
          );
        }
      } else if (hasTransitions.has(entityName)) {
        // .created() omits status on entity with transition graph
        const createdOffset = findCreatedOffset(rule, ensuresLines, cm.index);
        findings.push(
          rangeFinding(
            lineStarts,
            createdOffset,
            createdOffset + cm[0].length,
            "allium.created.missingStatus",
            `.created() on entity '${entityName}' omits the status field, but the entity has a transition graph. The initial state is unspecified.`,
            "warning",
          ),
        );
      }
    }
  }

  for (const [entityName, values] of statusByEntity.entries()) {
    const assigned = assignedByEntity.get(entityName) ?? new Set<string>();
    const transitions = transitionsByEntity.get(entityName) ?? new Map();

    const hasVariableAssignment = [...assigned].some((v) => !values.has(v));
    if (hasVariableAssignment) {
      continue;
    }

    const declaredTerminals = terminalByEntity.get(entityName);

    for (const value of values) {
      if (!assigned.has(value)) {
        const declOffset = statusDeclarationOffsets.get(
          `${entityName}:${value}`,
        );
        findings.push(
          rangeFinding(
            lineStarts,
            declOffset ?? 0,
            (declOffset ?? 0) + value.length,
            "allium.status.unreachableValue",
            `Status '${value}' in entity '${entityName}' is never assigned by any rule ensures clause.`,
            "warning",
          ),
        );
      }

      const isTerminal = declaredTerminals
        ? declaredTerminals.has(value)
        : isLikelyTerminalStatus(value);
      if (isTerminal) {
        continue;
      }
      const exits = transitions.get(value);
      if (exits && exits.size > 0) {
        continue;
      }
      const offset =
        assignmentLocations.get(`${entityName}:${value}`) ??
        statusDeclarationOffsets.get(`${entityName}:${value}`) ??
        0;
      findings.push(
        rangeFinding(
          lineStarts,
          offset,
          offset + value.length,
          "allium.status.noExit",
          `Status '${value}' in entity '${entityName}' has no observed transition to a different status.`,
          "warning",
        ),
      );
    }
  }

  // Rule 7c: every declared edge on `status` must be witnessed by a rule that
  // can produce it. Mirrors the Rust `allium.status.unwitnessedTransition`.
  for (const [entityName, edges] of collectStatusGraphEdges(text)) {
    const values = statusByEntity.get(entityName);
    if (!values) continue;
    const assigned = assignedByEntity.get(entityName) ?? new Set<string>();
    if ([...assigned].some((v) => !values.has(v))) continue;
    const produced = transitionsByEntity.get(entityName);
    const unguarded = unguardedTargets.get(entityName);
    for (const edge of edges) {
      const witnessed =
        produced?.get(edge.from)?.has(edge.to) || unguarded?.has(edge.to);
      if (!witnessed) {
        findings.push(
          rangeFinding(
            lineStarts,
            edge.start,
            edge.end,
            "allium.status.unwitnessedTransition",
            `Declared transition '${edge.from}' → '${edge.to}' on entity '${entityName}' is not produced by any rule.`,
            "warning",
          ),
        );
      }
    }
  }

  // Check rule-produced transitions against declared graph edges
  for (const [entityName, transitionMap] of transitionsByEntity.entries()) {
    const edges = declaredEdges.get(entityName);
    if (!edges) continue;
    for (const [from, targets] of transitionMap.entries()) {
      for (const to of targets) {
        if (from !== to && !edges.has(`${from}->${to}`)) {
          const offset =
            statusDeclarationOffsets.get(`${entityName}:${from}`) ?? 0;
          findings.push(
            rangeFinding(
              lineStarts,
              offset,
              offset + from.length,
              "allium.status.undeclaredTransition",
              `Rule produces transition '${from}' → '${to}' on entity '${entityName}', but this edge is not in the declared transition graph.`,
              "warning",
            ),
          );
        }
      }
    }
  }

  return findings;
}

// ---------------------------------------------------------------------------
// Process completeness (enhancements 4–6)
// ---------------------------------------------------------------------------

function findProcessCompletenessIssues(
  text: string,
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const statusByEntity = collectEntityStatusEnums(text);
  if (statusByEntity.size === 0) {
    return findings;
  }

  const contextTypes = collectContextBindingTypes(blocks);
  const fieldEntityTypes = collectFieldEntityTypes(text, statusByEntity);
  const { terminalByEntity } = collectEntityTerminalStatuses(text);
  const declaredEdges = collectDeclaredEdges(text);
  const statusDeclarationOffsets = collectEntityStatusDeclarationOffsets(text);

  // Parse declared edges into (from, to) pairs per entity
  const declaredEdgePairs = new Map<string, Array<[string, string]>>();
  for (const [entity, edgeSet] of declaredEdges.entries()) {
    const pairs: Array<[string, string]> = [];
    for (const edge of edgeSet) {
      const parts = edge.split("->");
      if (parts.length === 2) {
        pairs.push([parts[0], parts[1]]);
      }
    }
    declaredEdgePairs.set(entity, pairs);
  }

  // Collect provided triggers from surfaces
  const surfaces = blocks.filter((block) => block.kind === "surface");
  const providedTriggers = new Set<string>();
  for (const surface of surfaces) {
    for (const trigger of parseProvidesTriggerCalls(surface.body)) {
      providedTriggers.add(trigger.name);
    }
  }

  // Collect emitted triggers from rule ensures clauses
  const emittedTriggers = new Set<string>();
  const ruleBlocks = blocks.filter((block) => block.kind === "rule");
  const emitCallPattern = /^\s*ensures\s*:\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(/gm;
  for (const rule of ruleBlocks) {
    for (
      let match = emitCallPattern.exec(rule.body);
      match;
      match = emitCallPattern.exec(rule.body)
    ) {
      emittedTriggers.add(match[1]);
    }
  }

  // Track which entity.field combinations are ever assigned
  const assignedFields = new Set<string>();

  interface RuleData {
    name: string;
    triggerReachable: boolean;
    requiresFields: Array<{ entity: string; field: string; value: string }>;
    transitions: Array<{ entity: string; from: string; to: string }>;
    nameStartOffset: number;
    nameLength: number;
  }
  const rules: RuleData[] = [];

  for (const rule of ruleBlocks) {
    const bindingTypes = collectRuleBindingTypes(rule.body, contextTypes);
    const clauseLines = collectRuleClauseLines(rule.body);

    // Extract trigger name and check reachability
    const whenLine = rule.body.match(/^\s*when\s*:\s*(.+)$/m);
    let triggerReachable = true;
    if (whenLine) {
      const triggerLine = whenLine[1].trim();
      // Only check call-style triggers (no binding syntax, no temporal keywords)
      if (
        !triggerLine.includes(":") &&
        !/\b(becomes|<=|>=|<|>|if|exists)\b/.test(triggerLine)
      ) {
        const callMatch = triggerLine.match(/([A-Za-z_][A-Za-z0-9_]*)\s*\(/);
        if (callMatch) {
          const callName = callMatch[1];
          triggerReachable =
            providedTriggers.has(callName) || emittedTriggers.has(callName);
        }
      }
    }

    // Collect requires statuses per binding and non-status requires fields
    const requiresByBinding = new Map<string, Set<string>>();
    const requiresFields: Array<{
      entity: string;
      field: string;
      value: string;
    }> = [];

    for (const line of clauseLines) {
      if (line.clause !== "requires") {
        continue;
      }
      // Status requires: binding.status = value
      const statusReq = line.text.match(
        /([a-z_][a-z0-9_]*)\.status\s*=\s*([a-z_][a-z0-9_]*)\b/,
      );
      if (statusReq) {
        const binding = statusReq[1];
        const status = statusReq[2];
        const resolved = resolveBindingEntity(
          binding, status, bindingTypes, statusByEntity,
        );
        if (resolved) {
          const set = requiresByBinding.get(binding) ?? new Set<string>();
          set.add(status);
          requiresByBinding.set(binding, set);
        }
      }

      // Non-status field requires: binding.field = value (not .status)
      const fieldReqPattern =
        /([a-z_][a-z0-9_]*)\.([a-z_][a-z0-9_]*)\s*=\s*(true|false|[a-z_][a-z0-9_]*)\b/g;
      for (
        let fm = fieldReqPattern.exec(line.text);
        fm;
        fm = fieldReqPattern.exec(line.text)
      ) {
        if (fm[2] === "status") {
          continue;
        }
        const binding = fm[1];
        const field = fm[2];
        const value = fm[3];
        const entity = resolveBindingEntity(
          binding, undefined, bindingTypes, statusByEntity,
        );
        if (entity) {
          requiresFields.push({ entity, field, value });
        }
      }
    }

    // Collect field assignments from ensures clauses
    for (const line of clauseLines) {
      if (line.clause !== "ensures") {
        continue;
      }
      // Direct field assignment: binding.field = value
      const fieldAssignPattern =
        /([a-z_][a-z0-9_]*)\.([a-z_][a-z0-9_]*)\s*=\s*(true|false|[a-z_][a-z0-9_]*)\b/g;
      for (
        let fm = fieldAssignPattern.exec(line.text);
        fm;
        fm = fieldAssignPattern.exec(line.text)
      ) {
        const binding = fm[1];
        const field = fm[2];
        const value = fm[3];
        const entity = resolveBindingEntity(
          binding, field === "status" ? value : undefined,
          bindingTypes, statusByEntity,
        );
        if (entity) {
          assignedFields.add(`${entity}.${field}`);
          if (field === "status") {
            assignedFields.add(`${entity}.status.${value}`);
          }
        }
      }
      // Nested field assignment: binding.nested.field = value
      const nestedAssignPattern =
        /([a-z_][a-z0-9_]*)\.([a-z_][a-z0-9_]*)\.([a-z_][a-z0-9_]*)\s*=\s*(true|false|[a-z_][a-z0-9_]*)\b/g;
      for (
        let fm = nestedAssignPattern.exec(line.text);
        fm;
        fm = nestedAssignPattern.exec(line.text)
      ) {
        const rootBinding = fm[1];
        const nestedField = fm[2];
        const field = fm[3];
        const value = fm[4];
        const rootEntity = resolveBindingEntity(
          rootBinding, undefined, bindingTypes, statusByEntity,
        );
        if (rootEntity) {
          const nestedEntity =
            fieldEntityTypes.get(rootEntity)?.get(nestedField);
          if (nestedEntity) {
            assignedFields.add(`${nestedEntity}.${field}`);
            if (field === "status") {
              assignedFields.add(`${nestedEntity}.status.${value}`);
            }
          }
        }
      }
    }

    // Track .created() status assignments
    const ensuresLines = clauseLines.filter((l) => l.clause === "ensures");
    const ensuresText = ensuresLines.map((l) => l.text).join("\n");
    const createdCallPattern = /([A-Z][A-Za-z0-9_]*)\.created\s*\(/g;
    for (
      let cm = createdCallPattern.exec(ensuresText);
      cm;
      cm = createdCallPattern.exec(ensuresText)
    ) {
      const entityName = cm[1];
      const entityStatuses = statusByEntity.get(entityName);
      if (!entityStatuses) continue;
      assignedFields.add(`${entityName}.status`);
      // Find the status arg inside .created()
      const afterOpen = cm.index + cm[0].length;
      let depth = 1;
      let closeIdx = -1;
      for (let i = afterOpen; i < ensuresText.length; i++) {
        if (ensuresText[i] === "(") depth++;
        if (ensuresText[i] === ")") depth--;
        if (depth === 0) {
          closeIdx = i;
          break;
        }
      }
      if (closeIdx >= 0) {
        const argsText = ensuresText.slice(afterOpen, closeIdx);
        const statusArgMatch = argsText.match(
          /\bstatus\s*:\s*([a-z_][a-z0-9_]*)/,
        );
        if (statusArgMatch && entityStatuses.has(statusArgMatch[1])) {
          assignedFields.add(`${entityName}.status.${statusArgMatch[1]}`);
        }
      }
    }

    // Build transitions from requiresByBinding × ensures status assignments
    const transitions: Array<{ entity: string; from: string; to: string }> = [];
    for (const line of clauseLines) {
      if (line.clause !== "ensures") {
        continue;
      }
      const assignMatch = line.text.match(
        /([a-z_][a-z0-9_]*)\.status\s*=\s*([a-z_][a-z0-9_]*)\b/,
      );
      if (!assignMatch) continue;
      const binding = assignMatch[1];
      const target = assignMatch[2];
      const entity = resolveBindingEntity(
        binding, target, bindingTypes, statusByEntity,
      );
      if (!entity) continue;
      const sources = requiresByBinding.get(binding);
      if (sources) {
        for (const source of sources) {
          transitions.push({ entity, from: source, to: target });
        }
      }
    }

    rules.push({
      name: rule.name,
      triggerReachable,
      requiresFields,
      transitions,
      nameStartOffset: rule.nameStartOffset,
      nameLength: rule.name.length,
    });
  }

  // Enhancement 4: edge achievability
  for (const [entity, edges] of declaredEdgePairs.entries()) {
    if (!statusByEntity.has(entity)) continue;
    for (const [from, to] of edges) {
      // Find witnessing rules that produce this transition
      const witnesses = rules.filter((r) =>
        r.transitions.some(
          (t) => t.entity === entity && t.from === from && t.to === to,
        ),
      );
      if (witnesses.length === 0) {
        continue; // No witness — already caught by existing checks
      }
      const anyAchievable = witnesses.some((r) =>
        r.requiresFields.every((rf) =>
          assignedFields.has(`${rf.entity}.${rf.field}`),
        ),
      );
      if (!anyAchievable) {
        const offset =
          statusDeclarationOffsets.get(`${entity}:${from}`) ?? 0;
        findings.push(
          rangeFinding(
            lineStarts,
            offset,
            offset + from.length,
            "allium.process.deadTransition",
            `Transition '${from}' → '${to}' on entity '${entity}' is declared but unachievable: no witnessing rule's preconditions can be satisfied.`,
            "warning",
          ),
        );
      }
    }
  }

  // Enhancement 5: data flow analysis
  for (const r of rules) {
    for (const rf of r.requiresFields) {
      const key = `${rf.entity}.${rf.field}`;
      if (!assignedFields.has(key)) {
        findings.push(
          rangeFinding(
            lineStarts,
            r.nameStartOffset,
            r.nameStartOffset + r.nameLength,
            "allium.process.unsatisfiedRequires",
            `Rule '${r.name}' requires ${rf.entity}.${rf.field} = ${rf.value}, but no rule or surface in the spec ever sets this value.`,
            "warning",
          ),
        );
      }
    }
  }

  // Enhancement 6: deadlock detection
  for (const [entity, edges] of declaredEdgePairs.entries()) {
    const entityTerminals = terminalByEntity.get(entity);
    if (!entityTerminals) continue;
    const statuses = statusByEntity.get(entity);
    if (!statuses) continue;

    // Build achievable edge set
    const achievableEdges: Array<[string, string]> = edges.filter(
      ([_from, to]) => {
        const producers = rules.filter((r) =>
          r.transitions.some((t) => t.entity === entity && t.to === to),
        );
        if (producers.length === 0) {
          return assignedFields.has(`${entity}.status.${to}`);
        }
        return producers.some((r) =>
          r.requiresFields.every((rf) =>
            assignedFields.has(`${rf.entity}.${rf.field}`),
          ),
        );
      },
    );

    // For each non-terminal state, BFS to check if terminal is reachable
    for (const status of statuses) {
      if (entityTerminals.has(status)) continue;

      const visited = new Set<string>();
      const queue = [status];
      let foundTerminal = false;

      while (queue.length > 0) {
        const current = queue.shift()!;
        if (visited.has(current)) continue;
        visited.add(current);
        if (entityTerminals.has(current)) {
          foundTerminal = true;
          break;
        }
        for (const [from, to] of achievableEdges) {
          if (from === current) {
            queue.push(to);
          }
        }
      }

      if (!foundTerminal) {
        const hasInbound = achievableEdges.some(
          ([_from, to]) => to === status,
        );
        if (hasInbound || statuses.size <= 6) {
          const offset =
            statusDeclarationOffsets.get(`${entity}:${status}`) ?? 0;
          findings.push(
            rangeFinding(
              lineStarts,
              offset,
              offset + status.length,
              "allium.process.deadlock",
              `Entity '${entity}' can reach state '${status}' but has no achievable path from '${status}' to any terminal state.`,
              "warning",
            ),
          );
        }
      }
    }
  }

  return findings;
}

// ---------------------------------------------------------------------------
// Conflict detection (enhancement 7)
// ---------------------------------------------------------------------------

type ConflictTriggerKind =
  | { type: "call"; name: string }
  | { type: "temporal" }
  | { type: "unknown" };

function classifyTriggerKind(whenClause: string): ConflictTriggerKind {
  const trimmed = whenClause.trim();
  // Temporal: binding with comparison (e.g., Entity.field <= now), becomes,
  // or transitions_to
  if (
    /:[^\n]*(<=|>=|<|>)\s*now\b/.test(trimmed) ||
    /\bnow\s*[+-]\s*\d/.test(trimmed) ||
    /\bbecomes\b/.test(trimmed) ||
    /\btransitions_to\b/.test(trimmed)
  ) {
    return { type: "temporal" };
  }
  // Binding pattern: name : Type.something — check for temporal in value
  if (trimmed.includes(":")) {
    return { type: "temporal" };
  }
  // Call pattern: CallName(...)
  const callMatch = trimmed.match(/^([A-Za-z_][A-Za-z0-9_]*)\s*\(/);
  if (callMatch) {
    return { type: "call", name: callMatch[1] };
  }
  return { type: "unknown" };
}

function findConflictDetectionIssues(
  text: string,
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const statusByEntity = collectEntityStatusEnums(text);
  if (statusByEntity.size === 0) {
    return findings;
  }

  const contextTypes = collectContextBindingTypes(blocks);

  interface ConflictRule {
    name: string;
    nameStartOffset: number;
    nameLength: number;
    triggerKind: ConflictTriggerKind;
    requiresStatuses: Map<string, Set<string>>; // entity -> {statuses}
    ensuresStatuses: Map<string, string>; // entity -> target
  }

  const conflictRules: ConflictRule[] = [];
  const ruleBlocks = blocks.filter((block) => block.kind === "rule");

  for (const rule of ruleBlocks) {
    const bindingTypes = collectRuleBindingTypes(rule.body, contextTypes);
    const clauseLines = collectRuleClauseLines(rule.body);

    // Classify trigger
    const whenLine = rule.body.match(/^\s*when\s*:\s*(.+)$/m);
    let triggerKind: ConflictTriggerKind = { type: "unknown" };
    if (whenLine) {
      triggerKind = classifyTriggerKind(whenLine[1]);
    }

    // Collect requires statuses per entity
    const requiresStatuses = new Map<string, Set<string>>();
    for (const line of clauseLines) {
      if (line.clause !== "requires") continue;
      const statusReq = line.text.match(
        /([a-z_][a-z0-9_]*)\.status\s*=\s*([a-z_][a-z0-9_]*)\b/,
      );
      if (statusReq) {
        const binding = statusReq[1];
        const status = statusReq[2];
        const entity = resolveBindingEntity(
          binding, status, bindingTypes, statusByEntity,
        );
        if (entity) {
          const set = requiresStatuses.get(entity) ?? new Set<string>();
          set.add(status);
          requiresStatuses.set(entity, set);
        }
      }
    }

    // Collect ensures statuses per entity
    const ensuresStatuses = new Map<string, string>();
    for (const line of clauseLines) {
      if (line.clause !== "ensures") continue;
      const assignMatch = line.text.match(
        /([a-z_][a-z0-9_]*)\.status\s*=\s*([a-z_][a-z0-9_]*)\b/,
      );
      if (assignMatch) {
        const binding = assignMatch[1];
        const target = assignMatch[2];
        const entity = resolveBindingEntity(
          binding, target, bindingTypes, statusByEntity,
        );
        if (entity) {
          ensuresStatuses.set(entity, target);
        }
      }
    }

    conflictRules.push({
      name: rule.name,
      nameStartOffset: rule.nameStartOffset,
      nameLength: rule.name.length,
      triggerKind,
      requiresStatuses,
      ensuresStatuses,
    });
  }

  // Pairwise comparison for conflicts
  const reported = new Set<string>();
  for (let i = 0; i < conflictRules.length; i++) {
    for (let j = i + 1; j < conflictRules.length; j++) {
      const a = conflictRules[i];
      const b = conflictRules[j];

      // Skip if both are external calls — actor choice, not conflict
      if (a.triggerKind.type === "call" && b.triggerKind.type === "call") {
        continue;
      }

      // Check for overlapping requires (both can fire in same state)
      let compatible = false;
      for (const [entity, aStatuses] of a.requiresStatuses.entries()) {
        const bStatuses = b.requiresStatuses.get(entity);
        if (bStatuses) {
          for (const s of aStatuses) {
            if (bStatuses.has(s)) {
              compatible = true;
              break;
            }
          }
        }
        if (compatible) break;
      }
      if (!compatible) continue;

      // Check for conflicting ensures (same entity, different target)
      const key = `${i}:${j}`;
      for (const [entity, aTarget] of a.ensuresStatuses.entries()) {
        const bTarget = b.ensuresStatuses.get(entity);
        if (bTarget && aTarget !== bTarget && !reported.has(key)) {
          reported.add(key);
          findings.push(
            rangeFinding(
              lineStarts,
              a.nameStartOffset,
              a.nameStartOffset + a.nameLength,
              "allium.process.conflict",
              `Rules '${a.name}' and '${b.name}' can both fire when entity '${entity}' is in the same state, but set status to conflicting values ('${aTarget}' vs '${bTarget}').`,
              "warning",
            ),
          );
        }
      }
    }
  }

  return findings;
}

/** Resolve a binding name to an entity name using available strategies. */
function resolveBindingEntity(
  binding: string,
  target: string | undefined,
  bindingTypes: Map<string, string>,
  statusByEntity: Map<string, Set<string>>,
): string | undefined {
  let entityName = bindingTypes.get(binding);
  if (!entityName) {
    for (const [name] of statusByEntity) {
      if (name.toLowerCase() === binding.toLowerCase()) {
        entityName = name;
        break;
      }
    }
  }
  if (!entityName && target) {
    // Infer from target status: if value belongs to exactly one entity, use it
    const candidates = [...statusByEntity.entries()].filter(
      ([, values]) => values.has(target),
    );
    if (candidates.length === 1) {
      entityName = candidates[0][0];
    }
  }
  return entityName;
}

/** Collect field → entity type mappings for nested member access resolution. */
function collectFieldEntityTypes(
  text: string,
  statusByEntity: Map<string, Set<string>>,
): Map<string, Map<string, string>> {
  const result = new Map<string, Map<string, string>>();
  const entityPattern =
    /^\s*(?:external\s+)?entity\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/gm;
  for (
    let entity = entityPattern.exec(text);
    entity;
    entity = entityPattern.exec(text)
  ) {
    const entityName = entity[1];
    const open = text.indexOf("{", entity.index);
    if (open < 0) continue;
    const close = findMatchingBrace(text, open);
    if (close < 0) continue;
    const body = text.slice(open + 1, close);
    const fields = new Map<string, string>();
    const fieldPattern =
      /^\s*([a-z_][a-z0-9_]*)\s*:\s*([A-Z][A-Za-z0-9_]*)\b/gm;
    for (
      let fm = fieldPattern.exec(body);
      fm;
      fm = fieldPattern.exec(body)
    ) {
      if (statusByEntity.has(fm[2])) {
        fields.set(fm[1], fm[2]);
      }
    }
    if (fields.size > 0) {
      result.set(entityName, fields);
    }
  }
  return result;
}

/** Collect declared transition graph edges for edge validation. */
/** The edges of each entity's `transitions status { ... }` graph, with offsets. */
function collectStatusGraphEdges(
  text: string,
): Map<string, { from: string; to: string; start: number; end: number }[]> {
  const result = new Map<
    string,
    { from: string; to: string; start: number; end: number }[]
  >();
  const entityPattern =
    /^\s*entity\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/gm;
  for (
    let entity = entityPattern.exec(text);
    entity;
    entity = entityPattern.exec(text)
  ) {
    const open = text.indexOf("{", entity.index);
    const close = open < 0 ? -1 : findMatchingBrace(text, open);
    if (close < 0) continue;
    const graph = /\btransitions\s+status\s*\{/g;
    graph.lastIndex = open + 1;
    const gm = graph.exec(text);
    if (!gm || gm.index > close) continue;
    const gOpen = gm.index + gm[0].length - 1;
    const gClose = findMatchingBrace(text, gOpen);
    if (gClose < 0) continue;
    const edges: { from: string; to: string; start: number; end: number }[] = [];
    const edgePattern = /([a-z_][a-z0-9_]*)\s*->\s*([a-z_][a-z0-9_]*)/g;
    edgePattern.lastIndex = gOpen + 1;
    for (
      let em = edgePattern.exec(text);
      em && em.index < gClose;
      em = edgePattern.exec(text)
    ) {
      edges.push({
        from: em[1],
        to: em[2],
        start: em.index,
        end: em.index + em[0].length,
      });
    }
    result.set(entity[1], edges);
  }
  return result;
}

function collectDeclaredEdges(
  text: string,
): Map<string, Set<string>> {
  const result = new Map<string, Set<string>>();
  const entityPattern =
    /^\s*(?:external\s+)?entity\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/gm;
  for (
    let entity = entityPattern.exec(text);
    entity;
    entity = entityPattern.exec(text)
  ) {
    const entityName = entity[1];
    const open = text.indexOf("{", entity.index);
    if (open < 0) continue;
    const close = findMatchingBrace(text, open);
    if (close < 0) continue;
    const body = text.slice(open + 1, close);
    const transPattern = /\btransitions\s+\w+\s*\{/g;
    for (
      let tm = transPattern.exec(body);
      tm;
      tm = transPattern.exec(body)
    ) {
      const tOpen = body.indexOf("{", tm.index + tm[0].length - 1);
      if (tOpen < 0) continue;
      const tClose = findMatchingBrace(body, tOpen);
      if (tClose < 0) continue;
      const transBody = body.slice(tOpen + 1, tClose);
      const edges = new Set<string>();
      const edgePattern =
        /([a-z_][a-z0-9_]*)\s*->\s*([a-z_][a-z0-9_]*)/g;
      for (
        let em = edgePattern.exec(transBody);
        em;
        em = edgePattern.exec(transBody)
      ) {
        edges.add(`${em[1]}->${em[2]}`);
      }
      if (edges.size > 0) {
        result.set(entityName, edges);
      }
    }
  }
  return result;
}

/** Map a .created() match position in joined ensures text back to file offset. */
function findCreatedOffset(
  rule: { bodyStartOffset: number },
  ensuresLines: Array<{ startOffset: number; text: string }>,
  matchIndex: number,
): number {
  let consumed = 0;
  for (const line of ensuresLines) {
    const lineLen = line.text.length;
    if (consumed + lineLen >= matchIndex) {
      return rule.bodyStartOffset + line.startOffset + (matchIndex - consumed);
    }
    consumed += lineLen + 1; // +1 for the \n join separator
  }
  return rule.bodyStartOffset;
}

/** Map a status arg match within a .created() call back to file offset. */
function findCreatedCallOffset(
  rule: { bodyStartOffset: number },
  ensuresLines: Array<{ startOffset: number; text: string }>,
  createdMatchIndex: number,
  statusArgMatch: RegExpMatchArray,
): number {
  // The status value is within the args text, which starts after the opening paren.
  // statusArgMatch.index is relative to argsText, which starts at createdMatchIndex + createdMatch length.
  // For simplicity, find the line containing the status arg.
  const statusValueOffset =
    createdMatchIndex +
    (statusArgMatch.index ?? 0) +
    statusArgMatch[0].indexOf(statusArgMatch[1]);
  return findCreatedOffset(rule, ensuresLines, statusValueOffset);
}

function findDuplicateConfigKeys(
  text: string,
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const configBlocks = blocks.filter((block) => block.kind === "config");

  for (const block of configBlocks) {
    const seen = new Set<string>();
    const pattern = /^\s*([A-Za-z_][A-Za-z0-9_]*)\s*:/gm;
    for (
      let match = pattern.exec(block.body);
      match;
      match = pattern.exec(block.body)
    ) {
      const key = match[1];
      if (seen.has(key)) {
        const offset = block.bodyStartOffset + match.index;
        findings.push(
          rangeFinding(
            lineStarts,
            offset,
            offset + match[0].length,
            "allium.config.duplicateKey",
            `Config key '${key}' is declared more than once in this block.`,
            "error",
          ),
        );
      }
      seen.add(key);
    }
  }

  return findings;
}

function findConfigParameterShapeIssues(
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const configBlocks = blocks.filter((block) => block.kind === "config");
  const validPattern =
    /^\s*[A-Za-z_][A-Za-z0-9_]*\s*:\s*[A-Za-z_][A-Za-z0-9_<?>[\]| ]*\s*=\s*.+$/;
  const keyLinePattern = /^\s*([A-Za-z_][A-Za-z0-9_]*)\s*:/;

  for (const block of configBlocks) {
    const body = block.body;
    let cursor = 0;
    while (cursor < body.length) {
      const lineEnd = body.indexOf("\n", cursor);
      const end = lineEnd >= 0 ? lineEnd : body.length;
      const line = body.slice(cursor, end);
      const trimmed = line.trim();
      if (trimmed.length > 0 && !trimmed.startsWith("--")) {
        const keyMatch = line.match(keyLinePattern);
        if (keyMatch && !validPattern.test(line)) {
          const keyOffset =
            block.bodyStartOffset + cursor + line.indexOf(keyMatch[1]);
          findings.push(
            rangeFinding(
              lineStarts,
              keyOffset,
              keyOffset + keyMatch[1].length,
              "allium.config.invalidParameter",
              `Config parameter '${keyMatch[1]}' must declare both explicit type and default value.`,
              "error",
            ),
          );
        }
      }
      cursor = end + 1;
    }
  }
  return findings;
}

function findDuplicateDefaultNames(
  text: string,
  lineStarts: number[],
): Finding[] {
  const findings: Finding[] = [];
  const seen = new Set<string>();
  const pattern =
    /^\s*default\s+[A-Za-z_][A-Za-z0-9_]*(?:\/[A-Za-z_][A-Za-z0-9_]*)?(?:\s+([A-Za-z_][A-Za-z0-9_]*))?\s*=/gm;
  for (let match = pattern.exec(text); match; match = pattern.exec(text)) {
    const instanceName = match[1];
    if (!instanceName) {
      continue;
    }
    if (seen.has(instanceName)) {
      const offset = match.index + match[0].indexOf(instanceName);
      findings.push(
        rangeFinding(
          lineStarts,
          offset,
          offset + instanceName.length,
          "allium.default.duplicateName",
          `Default instance '${instanceName}' is declared more than once.`,
          "error",
        ),
      );
    }
    seen.add(instanceName);
  }
  return findings;
}

function findDefaultTypeReferenceIssues(
  text: string,
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const declaredTypes = new Set<string>([
    ...collectDeclaredTypeNames(text),
    "String",
    "Integer",
    "Decimal",
    "Boolean",
    "Timestamp",
    "Duration",
    "List",
    "Set",
    "Map",
  ]);
  const aliases = new Set(
    blocks
      .filter((block) => block.kind === "use")
      .map((block) => block.alias ?? block.name),
  );
  const pattern =
    /^\s*default\s+([A-Za-z_][A-Za-z0-9_]*(?:\/[A-Za-z_][A-Za-z0-9_]*)?)(?:\s+[A-Za-z_][A-Za-z0-9_]*)?\s*=/gm;
  for (let match = pattern.exec(text); match; match = pattern.exec(text)) {
    const typeName = match[1];
    const offset = match.index + match[0].indexOf(typeName);
    findings.push(
      ...validateTypeNameReference(
        typeName,
        offset,
        lineStarts,
        declaredTypes,
        aliases,
        "allium.default.undefinedType",
        "allium.reference.undefinedImportedAlias",
      ),
    );
  }
  return findings;
}

function findEnumDeclarationIssues(
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const enumBlocks = blocks.filter((block) => block.kind === "enum");

  for (const block of enumBlocks) {
    const literals = new Set<string>();
    let foundAny = false;
    const literalPattern = /\b([a-z_][a-z0-9_]*)\b/g;
    for (
      let literal = literalPattern.exec(block.body);
      literal;
      literal = literalPattern.exec(block.body)
    ) {
      foundAny = true;
      const value = literal[1];
      if (literals.has(value)) {
        const offset = block.bodyStartOffset + literal.index;
        findings.push(
          rangeFinding(
            lineStarts,
            offset,
            offset + value.length,
            "allium.enum.duplicateLiteral",
            `Enum '${block.name}' declares literal '${value}' more than once.`,
            "error",
          ),
        );
      }
      literals.add(value);
    }

    if (!foundAny) {
      findings.push(
        rangeFinding(
          lineStarts,
          block.nameStartOffset,
          block.nameStartOffset + block.name.length,
          "allium.enum.empty",
          `Enum '${block.name}' should declare at least one literal.`,
          "warning",
        ),
      );
    }
  }

  return findings;
}

function findSumTypeIssues(text: string, lineStarts: number[]): Finding[] {
  const findings: Finding[] = [];
  const variants = parseVariantDeclarations(text);
  const variantsByBase = new Map<string, Set<string>>();
  for (const variant of variants) {
    const set = variantsByBase.get(variant.base) ?? new Set<string>();
    set.add(variant.name);
    variantsByBase.set(variant.base, set);
  }

  const entities = parseEntityBlocks(text);
  const discriminatorByEntity = new Map<string, Set<string>>();
  for (const entity of entities) {
    for (const field of entity.pipeFields) {
      if (!field.hasCapitalizedName) {
        continue;
      }
      if (!field.allNamesCapitalized) {
        findings.push(
          rangeFinding(
            lineStarts,
            field.startOffset,
            field.startOffset + field.rawNames.length,
            "allium.sum.invalidDiscriminator",
            `Entity '${entity.name}' discriminator '${field.fieldName}' must use only capitalized variant names.`,
            "error",
          ),
        );
        continue;
      }

      const listed = new Set(field.names);
      discriminatorByEntity.set(entity.name, listed);
      const declaredForBase =
        variantsByBase.get(entity.name) ?? new Set<string>();
      const missingVariants = field.names.filter(
        (name) => !declaredForBase.has(name),
      );
      if (
        missingVariants.length === field.names.length &&
        declaredForBase.size === 0
      ) {
        findings.push(
          rangeFinding(
            lineStarts,
            field.startOffset,
            field.startOffset + field.rawNames.length,
            "allium.sum.v1InlineEnum",
            `Entity '${entity.name}' field '${field.fieldName}' uses capitalised pipe values with no variant declarations. In v3, capitalised values are variant references requiring 'variant X : ${entity.name}' declarations. Use lowercase values for a plain enum.`,
            "error",
          ),
        );
      } else {
        for (const name of missingVariants) {
          findings.push(
            rangeFinding(
              lineStarts,
              field.startOffset,
              field.startOffset + field.rawNames.length,
              "allium.sum.discriminatorUnknownVariant",
              `Entity '${entity.name}' discriminator references '${name}' without matching 'variant ${name} : ${entity.name}'.`,
              "error",
            ),
          );
        }
      }
    }
  }

  for (const variant of variants) {
    const listed = discriminatorByEntity.get(variant.base);
    if (!listed || listed.has(variant.name)) {
      continue;
    }
    findings.push(
      rangeFinding(
        lineStarts,
        variant.startOffset,
        variant.startOffset + variant.name.length,
        "allium.sum.variantMissingInDiscriminator",
        `Variant '${variant.name}' extends '${variant.base}' but is missing from '${variant.base}' discriminator field.`,
        "error",
      ),
    );
  }

  for (const entity of entities) {
    if (!discriminatorByEntity.has(entity.name)) {
      continue;
    }
    const pattern = new RegExp(
      `\\b${escapeRegex(entity.name)}\\.created\\s*\\(`,
      "g",
    );
    for (let match = pattern.exec(text); match; match = pattern.exec(text)) {
      if (isCommentLineAtIndex(text, match.index)) {
        continue;
      }
      findings.push(
        rangeFinding(
          lineStarts,
          match.index,
          match.index + entity.name.length,
          "allium.sum.baseInstantiation",
          `Base entity '${entity.name}' with discriminator cannot be instantiated directly; instantiate a variant instead.`,
          "error",
        ),
      );
    }
  }

  const missingKeywordPattern =
    /^\s*([A-Z][A-Za-z0-9_]*)\s*:\s*([A-Z][A-Za-z0-9_]*)\s*\{/gm;
  for (
    let match = missingKeywordPattern.exec(text);
    match;
    match = missingKeywordPattern.exec(text)
  ) {
    const lineEnd = text.indexOf("\n", match.index);
    const line = text.slice(
      text.lastIndexOf("\n", match.index) + 1,
      lineEnd >= 0 ? lineEnd : text.length,
    );
    if (
      /^\s*(entity|external\s+entity|value|variant|rule|surface|actor|enum|config|context)\b/.test(
        line,
      )
    ) {
      continue;
    }
    findings.push(
      rangeFinding(
        lineStarts,
        match.index,
        match.index + match[1].length,
        "allium.sum.missingVariantKeyword",
        `Declaration '${match[1]} : ${match[2]} { ... }' must use 'variant ${match[1]} : ${match[2]} { ... }'.`,
        "error",
      ),
    );
  }

  return findings;
}

function findUnguardedVariantFieldAccessIssues(
  text: string,
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const variants = parseVariantFieldDefinitions(text);
  if (variants.length === 0) {
    return findings;
  }
  const discriminatorByBase = collectDiscriminatorFieldsByEntity(text);
  const variantFieldsByBase = new Map<
    string,
    Map<string, { variant: string; field: string }>
  >();
  for (const variant of variants) {
    const byField = variantFieldsByBase.get(variant.base) ?? new Map();
    for (const field of variant.fields) {
      byField.set(field, { variant: variant.name, field });
    }
    variantFieldsByBase.set(variant.base, byField);
  }

  const contextTypes = collectContextBindingTypes(blocks);
  const rules = blocks.filter((block) => block.kind === "rule");
  for (const rule of rules) {
    const bindingTypes = collectRuleBindingTypes(rule.body, contextTypes);
    const guardByBinding = new Map<string, Set<string>>();
    const lines = collectRuleClauseLines(rule.body);
    for (const line of lines) {
      const guard = line.text.match(
        /([a-z_][a-z0-9_]*)\.([A-Za-z_][A-Za-z0-9_]*)\s*=\s*([A-Z][A-Za-z0-9_]*)/,
      );
      if (!guard) {
        continue;
      }
      const binding = guard[1];
      const discriminator = guard[2];
      const variant = guard[3];
      const base = bindingTypes.get(binding);
      if (!base || discriminatorByBase.get(base) !== discriminator) {
        continue;
      }
      const set = guardByBinding.get(binding) ?? new Set<string>();
      set.add(variant);
      guardByBinding.set(binding, set);
    }

    const accessPattern = /([a-z_][a-z0-9_]*)\.([A-Za-z_][A-Za-z0-9_]*)\b/g;
    for (
      let access = accessPattern.exec(rule.body);
      access;
      access = accessPattern.exec(rule.body)
    ) {
      if (isCommentLineAtIndex(rule.body, access.index)) {
        continue;
      }
      const binding = access[1];
      const field = access[2];
      const base = bindingTypes.get(binding);
      if (!base) {
        continue;
      }
      const variantField = variantFieldsByBase.get(base)?.get(field);
      if (!variantField) {
        continue;
      }
      const guards = guardByBinding.get(binding);
      if (guards && guards.has(variantField.variant)) {
        continue;
      }
      const absoluteOffset = rule.bodyStartOffset + access.index;
      findings.push(
        rangeFinding(
          lineStarts,
          absoluteOffset,
          absoluteOffset + access[0].length,
          "allium.sum.unguardedVariantFieldAccess",
          `Variant-specific field access '${access[0]}' requires a guard on ${binding}.${discriminatorByBase.get(base)} = ${variantField.variant}.`,
          "error",
        ),
      );
    }
  }

  return findings;
}

function findTypeReferenceIssues(
  text: string,
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const declaredTypes = new Set<string>([
    ...collectDeclaredTypeNames(text),
    "String",
    "Integer",
    "Decimal",
    "Boolean",
    "Timestamp",
    "Duration",
    "List",
    "Set",
    "Map",
  ]);
  const aliases = new Set(
    blocks
      .filter((block) => block.kind === "use")
      .map((block) => block.alias ?? block.name),
  );

  const typeSites = collectFieldTypeSites(text);
  for (const site of typeSites) {
    const pattern = /([A-Za-z_][A-Za-z0-9_]*(?:\/[A-Za-z_][A-Za-z0-9_]*)?)/g;
    for (
      let token = pattern.exec(site.typeExpression);
      token;
      token = pattern.exec(site.typeExpression)
    ) {
      const value = token[1];
      const absoluteOffset = site.startOffset + token.index;
      if (value.includes("/")) {
        const alias = value.split("/")[0];
        if (!aliases.has(alias)) {
          findings.push(
            rangeFinding(
              lineStarts,
              absoluteOffset,
              absoluteOffset + value.length,
              "allium.reference.undefinedImportedAlias",
              `Type reference '${value}' uses unknown import alias '${alias}'.`,
              "error",
            ),
          );
        }
        continue;
      }
      if (/^[a-z]/.test(value)) {
        continue;
      }
      if (!declaredTypes.has(value)) {
        findings.push(
          rangeFinding(
            lineStarts,
            absoluteOffset,
            absoluteOffset + value.length,
            "allium.type.undefinedReference",
            `Type reference '${value}' is not declared locally or imported.`,
            "error",
          ),
        );
      }
    }
  }

  return findings;
}

/**
 * Checks relationship fields (`name: R with predicate`) in entities, external
 * entities and variants, including the reverse form `Other.name: R with p`.
 * Mirrors the Rust `check_relationship_types` (ALP-30): `T?` and `Set<T>`
 * state their cardinality, a bare `T` is deprecated and any other type is
 * invalid. Targets of `T?`, `Set<T>` and bare `T` must be declared.
 */
function findRelationshipReferenceIssues(
  text: string,
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const declarations = parseDeclarations(text);
  if (!declarations) {
    return findings;
  }
  const declaredTypes = new Set<string>(collectDeclaredTypeNames(text));
  const aliases = new Set(
    blocks
      .filter((block) => block.kind === "use")
      .map((block) => block.alias ?? block.name),
  );

  for (const field of collectRelationshipFields(declarations)) {
    const { rel } = field;
    if (rel.kind === "invalid") {
      const span = exprSpan(rel.source);
      findings.push(
        rangeFinding(
          lineStarts,
          span.start,
          span.end,
          "allium.relationship.invalidType",
          `Relationship '${field.name}' has type \`${typeText(rel.source)}\`. A relationship holds \`T?\` (at most one) or \`Set<T>\` (any number) of an entity \`T\`.`,
          "error",
        ),
      );
      continue;
    }
    const targetSpan = exprSpan(rel.target);
    findings.push(
      ...validateTypeNameReference(
        typeText(rel.target),
        targetSpan.start,
        lineStarts,
        declaredTypes,
        aliases,
        "allium.type.undefinedReference",
        "allium.reference.undefinedImportedAlias",
      ),
    );
    if (rel.kind === "implicit") {
      const span = exprSpan(rel.source);
      const ty = typeText(rel.source);
      const one = `\`${ty}?\``;
      const many = `\`Set<${ty}>\``;
      const advice =
        rel.cardinality === "many"
          ? `Its plural name makes it a collection, so write ${many}.`
          : rel.cardinality === "atMostOne"
            ? `Its singular name makes it at most one, so write ${one}.`
            : `Its name does not say how many: write ${one} for at most one or ${many} for any number.`;
      findings.push(
        rangeFinding(
          lineStarts,
          span.start,
          span.end,
          "allium.relationship.implicitCardinality",
          `Relationship '${field.name}' takes its cardinality from its name, which is deprecated. ${advice} ${PLURAL_FORMS_NOTE}`,
          "warning",
        ),
      );
    }
  }

  return findings;
}

/**
 * Checks entity names in value position (ALP-30). An entity's name means all
 * its instances; the v3 plural (`Users`) is deprecated, and a capitalised
 * name in a collection position that names nothing is unknown. Mirrors the
 * Rust `check_plural_collections`. Qualified `alias/Things` is not checked
 * here: the analyser does not see the imported module's declarations.
 */
function findPluralCollectionIssues(
  text: string,
  lineStarts: number[],
): Finding[] {
  const declarations = parseDeclarations(text);
  if (!declarations) {
    return [];
  }
  return collectCollectionNameSites(declarations).map((site) =>
    site.entity
      ? rangeFinding(
          lineStarts,
          site.start,
          site.end,
          "allium.collection.pluralName",
          `\`${site.name}\` for all instances of \`${site.entity}\` is deprecated. Write \`${site.entity}\`: an entity's name used as a value means all its instances. ${PLURAL_FORMS_NOTE}`,
          "warning",
        )
      : rangeFinding(
          lineStarts,
          site.start,
          site.end,
          "allium.collection.unknownEntity",
          `\`${site.name}\` is not a declared entity. For all instances of an entity, write the entity's name. ${PLURAL_FORMS_NOTE}`,
          "warning",
        ),
  );
}

/** A quick fix for a deprecated plural form (ALP-30). */
export interface PluralFormFix {
  code:
    | "allium.collection.pluralName"
    | "allium.relationship.implicitCardinality";
  title: string;
  startOffset: number;
  endOffset: number;
  newText: string;
  /**
   * Whether the fix keeps the meaning the deprecated form had, so it can be
   * applied without a choice. An undecided relationship gets two fixes, and
   * neither is safe.
   */
  safe: boolean;
}

/**
 * Quick fixes for `allium.collection.pluralName` (write the singular) and
 * `allium.relationship.implicitCardinality` (write `T?` or `Set<T>`). Offsets
 * match the findings' ranges.
 */
export function planPluralFormFixes(text: string): PluralFormFix[] {
  const declarations = parseDeclarations(text);
  if (!declarations) {
    return [];
  }
  const fixes: PluralFormFix[] = [];
  for (const site of collectCollectionNameSites(declarations)) {
    if (!site.entity) continue;
    fixes.push({
      code: "allium.collection.pluralName",
      title: `Replace \`${site.name}\` with \`${site.entity}\``,
      startOffset: site.start,
      endOffset: site.end,
      newText: site.entity,
      safe: true,
    });
  }
  for (const { rel } of collectRelationshipFields(declarations)) {
    if (rel.kind !== "implicit") continue;
    const span = exprSpan(rel.source);
    const ty = typeText(rel.source);
    const range = {
      code: "allium.relationship.implicitCardinality" as const,
      startOffset: span.start,
      endOffset: span.end,
    };
    const safe = rel.cardinality !== "undecided";
    if (rel.cardinality !== "many") {
      fixes.push({
        ...range,
        title: `Write \`${ty}?\` (at most one)`,
        newText: `${ty}?`,
        safe,
      });
    }
    if (rel.cardinality !== "atMostOne") {
      fixes.push({
        ...range,
        title: `Write \`Set<${ty}>\` (any number)`,
        newText: `Set<${ty}>`,
        safe,
      });
    }
  }
  return fixes;
}

function findRuleTypeReferenceIssues(
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
  text: string,
): Finding[] {
  const findings: Finding[] = [];
  const declaredTypes = new Set<string>(collectDeclaredTypeNames(text));
  const aliases = new Set(
    blocks
      .filter((block) => block.kind === "use")
      .map((block) => block.alias ?? block.name),
  );
  const ruleBlocks = blocks.filter((block) => block.kind === "rule");
  const patterns = [
    /^\s*when\s*:\s*[A-Za-z_][A-Za-z0-9_]*\s*:\s*([A-Za-z_][A-Za-z0-9_]*(?:\/[A-Za-z_][A-Za-z0-9_]*)?)\./gm,
    /^\s*when\s*:\s*([A-Za-z_][A-Za-z0-9_]*(?:\/[A-Za-z_][A-Za-z0-9_]*)?)\.created\s*\(/gm,
    /^\s*ensures\s*:\s*([A-Za-z_][A-Za-z0-9_]*(?:\/[A-Za-z_][A-Za-z0-9_]*)?)\.created\s*\(/gm,
  ];

  for (const rule of ruleBlocks) {
    for (const pattern of patterns) {
      for (
        let match = pattern.exec(rule.body);
        match;
        match = pattern.exec(rule.body)
      ) {
        const typeName = match[1];
        const offset =
          rule.bodyStartOffset + match.index + match[0].indexOf(typeName);
        findings.push(
          ...validateTypeNameReference(
            typeName,
            offset,
            lineStarts,
            declaredTypes,
            aliases,
            "allium.rule.undefinedTypeReference",
            "allium.reference.undefinedImportedAlias",
          ),
        );
      }
    }
  }
  return findings;
}

function findRuleUndefinedBindingIssues(
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
  text: string,
): Finding[] {
  const findings: Finding[] = [];
  const contextBindings = collectContextBindingNames(blocks);
  const defaultInstances = collectDefaultInstanceNames(text);
  const ruleBlocks = blocks.filter((block) => block.kind === "rule");

  for (const rule of ruleBlocks) {
    const bound = collectRuleBoundNames(
      rule.body,
      contextBindings,
      defaultInstances,
    );
    const seenUnknown = new Set<string>();
    const referencePattern = /\b([a-z_][a-z0-9_]*)\s*\./g;
    for (
      let match = referencePattern.exec(rule.body);
      match;
      match = referencePattern.exec(rule.body)
    ) {
      if (match.index > 0 && rule.body[match.index - 1] === ".") {
        continue;
      }
      if (isCommentLineAtIndex(rule.body, match.index)) {
        continue;
      }
      if (isInsideDoubleQuotedStringAtIndex(rule.body, match.index)) {
        continue;
      }
      const root = match[1];
      if (root === "config" || root === "now" || bound.has(root)) {
        continue;
      }
      if (seenUnknown.has(root)) {
        continue;
      }
      seenUnknown.add(root);
      const absoluteOffset =
        rule.bodyStartOffset + match.index + match[0].indexOf(root);
      findings.push(
        rangeFinding(
          lineStarts,
          absoluteOffset,
          absoluteOffset + root.length,
          "allium.rule.undefinedBinding",
          `Rule '${rule.name}' references '${root}' but no matching binding exists in context, trigger params, default instances, or local lets.`,
          "error",
        ),
      );
    }

    const existsPattern = /\bexists\s+([a-z_][a-z0-9_]*)\b/g;
    for (
      let match = existsPattern.exec(rule.body);
      match;
      match = existsPattern.exec(rule.body)
    ) {
      const root = match[1];
      if (isCommentLineAtIndex(rule.body, match.index)) {
        continue;
      }
      if (root === "config" || root === "now" || bound.has(root)) {
        continue;
      }
      if (seenUnknown.has(root)) {
        continue;
      }
      seenUnknown.add(root);
      const absoluteOffset =
        rule.bodyStartOffset + match.index + match[0].indexOf(root);
      findings.push(
        rangeFinding(
          lineStarts,
          absoluteOffset,
          absoluteOffset + root.length,
          "allium.rule.undefinedBinding",
          `Rule '${rule.name}' references '${root}' but no matching binding exists in context, trigger params, default instances, or local lets.`,
          "error",
        ),
      );
    }

    const forInPattern =
      /^\s*for\s+[A-Za-z_][A-Za-z0-9_]*\s+in\s+([a-z_][a-z0-9_]*)\b/gm;
    for (
      let match = forInPattern.exec(rule.body);
      match;
      match = forInPattern.exec(rule.body)
    ) {
      const root = match[1];
      if (root === "config" || root === "now" || bound.has(root)) {
        continue;
      }
      if (seenUnknown.has(root)) {
        continue;
      }
      seenUnknown.add(root);
      const absoluteOffset =
        rule.bodyStartOffset + match.index + match[0].indexOf(root);
      findings.push(
        rangeFinding(
          lineStarts,
          absoluteOffset,
          absoluteOffset + root.length,
          "allium.rule.undefinedBinding",
          `Rule '${rule.name}' references '${root}' but no matching binding exists in context, trigger params, default instances, or local lets.`,
          "error",
        ),
      );
    }
  }

  return findings;
}

function findContextBindingIssues(
  text: string,
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const localEntityTypes = new Set<string>();
  const declaredEntityPattern =
    /^\s*(?:external\s+)?entity\s+([A-Za-z_][A-Za-z0-9_]*)\b/gm;
  for (
    let match = declaredEntityPattern.exec(text);
    match;
    match = declaredEntityPattern.exec(text)
  ) {
    localEntityTypes.add(match[1]);
  }
  const variantPattern = /^\s*variant\s+([A-Za-z_][A-Za-z0-9_]*)\s*:/gm;
  for (
    let match = variantPattern.exec(text);
    match;
    match = variantPattern.exec(text)
  ) {
    localEntityTypes.add(match[1]);
  }

  const importAliases = new Set(
    blocks
      .filter((block) => block.kind === "use")
      .map((block) => block.alias ?? block.name),
  );
  const contextBlocks = blocks.filter((block) => block.kind === "given");
  const bindingPattern =
    /^\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([A-Za-z_][A-Za-z0-9_]*(?:\/[A-Za-z_][A-Za-z0-9_]*)?)\s*$/gm;

  for (const block of contextBlocks) {
    const seenBindings = new Set<string>();
    for (
      let match = bindingPattern.exec(block.body);
      match;
      match = bindingPattern.exec(block.body)
    ) {
      const bindingName = match[1];
      const bindingType = match[2];
      const bindingOffset =
        block.bodyStartOffset + match.index + match[0].indexOf(bindingName);

      if (seenBindings.has(bindingName)) {
        findings.push(
          rangeFinding(
            lineStarts,
            bindingOffset,
            bindingOffset + bindingName.length,
            "allium.context.duplicateBinding",
            `Context binding '${bindingName}' is declared more than once.`,
            "error",
          ),
        );
      }
      seenBindings.add(bindingName);

      if (bindingType.includes("/")) {
        const alias = bindingType.split("/")[0];
        if (!importAliases.has(alias)) {
          const typeOffset =
            block.bodyStartOffset + match.index + match[0].indexOf(bindingType);
          findings.push(
            rangeFinding(
              lineStarts,
              typeOffset,
              typeOffset + bindingType.length,
              "allium.context.undefinedType",
              `Context binding type '${bindingType}' does not resolve to a local entity or imported alias.`,
              "error",
            ),
          );
        }
        continue;
      }

      if (!localEntityTypes.has(bindingType)) {
        const typeOffset =
          block.bodyStartOffset + match.index + match[0].indexOf(bindingType);
        findings.push(
          rangeFinding(
            lineStarts,
            typeOffset,
            typeOffset + bindingType.length,
            "allium.context.undefinedType",
            `Context binding type '${bindingType}' does not resolve to a local entity or imported alias.`,
            "error",
          ),
        );
      }
    }
  }

  return findings;
}

function collectContextBindingNames(
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Set<string> {
  const names = new Set<string>();
  const contextBlocks = blocks.filter((block) => block.kind === "given");
  const bindingPattern = /^\s*([A-Za-z_][A-Za-z0-9_]*)\s*:/gm;
  for (const block of contextBlocks) {
    for (
      let match = bindingPattern.exec(block.body);
      match;
      match = bindingPattern.exec(block.body)
    ) {
      names.add(match[1]);
    }
  }
  return names;
}

function collectContextBindingTypes(
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Map<string, string> {
  const types = new Map<string, string>();
  const contextBlocks = blocks.filter((block) => block.kind === "given");
  const pattern =
    /^\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([A-Za-z_][A-Za-z0-9_]*(?:\/[A-Za-z_][A-Za-z0-9_]*)?)\s*$/gm;
  for (const block of contextBlocks) {
    for (
      let match = pattern.exec(block.body);
      match;
      match = pattern.exec(block.body)
    ) {
      const binding = match[1];
      const typeRef = match[2];
      if (typeRef.includes("/")) {
        continue;
      }
      types.set(binding, typeRef);
    }
  }
  return types;
}

function collectRuleBindingTypes(
  ruleBody: string,
  contextTypes: Map<string, string>,
): Map<string, string> {
  const bindingTypes = new Map<string, string>(contextTypes);
  const whenTyped =
    /^\s*when\s*:\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([A-Za-z_][A-Za-z0-9_]*)(?:\/[A-Za-z_][A-Za-z0-9_]*)?\./m;
  const whenMatch = ruleBody.match(whenTyped);
  if (whenMatch) {
    bindingTypes.set(whenMatch[1], whenMatch[2]);
  }
  return bindingTypes;
}

function collectRuleClauseLines(ruleBody: string): Array<{
  clause: "requires" | "ensures" | "other";
  text: string;
  startOffset: number;
}> {
  const lines: Array<{
    clause: "requires" | "ensures" | "other";
    text: string;
    startOffset: number;
  }> = [];
  let current: "requires" | "ensures" | "other" = "other";
  let cursor = 0;
  while (cursor < ruleBody.length) {
    const lineEnd = ruleBody.indexOf("\n", cursor);
    const end = lineEnd >= 0 ? lineEnd : ruleBody.length;
    const text = ruleBody.slice(cursor, end);
    const trimmed = text.trim();
    if (/^\s*requires\s*:/.test(text)) {
      current = "requires";
    } else if (/^\s*ensures\s*:/.test(text)) {
      current = "ensures";
    } else if (/^\s*(when|let|for)\b/.test(text)) {
      current = "other";
    } else if (trimmed.length === 0) {
      current = "other";
    }
    lines.push({ clause: current, text, startOffset: cursor });
    cursor = end + 1;
  }
  return lines;
}

function collectEntityStatusDeclarationOffsets(
  text: string,
): Map<string, number> {
  const offsets = new Map<string, number>();
  const entityPattern =
    /^\s*(?:external\s+)?entity\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/gm;
  for (
    let entity = entityPattern.exec(text);
    entity;
    entity = entityPattern.exec(text)
  ) {
    const entityName = entity[1];
    const open = text.indexOf("{", entity.index);
    if (open < 0) {
      continue;
    }
    const close = findMatchingBrace(text, open);
    if (close < 0) {
      continue;
    }
    const body = text.slice(open + 1, close);
    const statusMatch = body.match(
      /^\s*status\s*:\s*([a-z_][a-z0-9_]*(?:\s*\|\s*[a-z_][a-z0-9_]*)+)\s*$/m,
    );
    if (!statusMatch) {
      continue;
    }
    const values = statusMatch[1]
      .split("|")
      .map((value) => value.trim())
      .filter(Boolean);
    const base =
      open +
      1 +
      body.indexOf(statusMatch[0]) +
      statusMatch[0].indexOf(statusMatch[1]);
    for (const value of values) {
      offsets.set(
        `${entityName}:${value}`,
        base + statusMatch[1].indexOf(value),
      );
    }
  }
  return offsets;
}

function isLikelyTerminalStatus(status: string): boolean {
  return /^(completed|cancelled|canceled|expired|closed|deleted|archived|failed|rejected|done)$/.test(
    status,
  );
}

/**
 * Collect declared terminal statuses from `terminal:` declarations inside
 * `transitions` blocks. Also tracks which entities have transition graphs.
 */
function collectEntityTerminalStatuses(text: string): {
  terminalByEntity: Map<string, Set<string>>;
  hasTransitions: Set<string>;
} {
  const terminalByEntity = new Map<string, Set<string>>();
  const hasTransitions = new Set<string>();
  const entityPattern =
    /^\s*(?:external\s+)?entity\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/gm;
  for (
    let entity = entityPattern.exec(text);
    entity;
    entity = entityPattern.exec(text)
  ) {
    const entityName = entity[1];
    const open = text.indexOf("{", entity.index);
    if (open < 0) continue;
    const close = findMatchingBrace(text, open);
    if (close < 0) continue;
    const body = text.slice(open + 1, close);

    const transPattern = /\btransitions\s+\w+\s*\{/g;
    for (
      let tm = transPattern.exec(body);
      tm;
      tm = transPattern.exec(body)
    ) {
      hasTransitions.add(entityName);
      const tOpen = body.indexOf("{", tm.index + tm[0].length - 1);
      if (tOpen < 0) continue;
      const tClose = findMatchingBrace(body, tOpen);
      if (tClose < 0) continue;
      const transBody = body.slice(tOpen + 1, tClose);
      const terminalMatch = transBody.match(
        /\bterminal\s*:\s*([^\n}]+)/,
      );
      if (terminalMatch) {
        const statuses = terminalMatch[1]
          .split(",")
          .map((s) => s.trim())
          .filter((s) => /^[a-z_][a-z0-9_]*$/.test(s));
        if (statuses.length > 0) {
          terminalByEntity.set(entityName, new Set(statuses));
        }
      }
    }
  }
  return { terminalByEntity, hasTransitions };
}

function collectDefaultInstanceNames(text: string): Set<string> {
  const names = new Set<string>();
  const pattern =
    /^\s*default\s+([A-Za-z_][A-Za-z0-9_]*)(?:\s+([A-Za-z_][A-Za-z0-9_]*))?\s*=/gm;
  for (let match = pattern.exec(text); match; match = pattern.exec(text)) {
    names.add(match[2] ?? match[1]);
  }
  return names;
}

function collectRuleBoundNames(
  ruleBody: string,
  contextBindings: Set<string>,
  defaultInstances: Set<string>,
): Set<string> {
  const bound = new Set<string>([...contextBindings, ...defaultInstances]);
  const whenBindingPattern =
    /^\s*when\s*:\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*[A-Za-z_][A-Za-z0-9_]*(?:\/[A-Za-z_][A-Za-z0-9_]*)?\./m;
  const whenBindingMatch = ruleBody.match(whenBindingPattern);
  if (whenBindingMatch) {
    bound.add(whenBindingMatch[1]);
  }

  const whenCallPattern =
    /^\s*when\s*:\s*[A-Za-z_][A-Za-z0-9_]*(?:\/[A-Za-z_][A-Za-z0-9_]*)?\s*\(([^)]*)\)/m;
  const whenCallMatch = ruleBody.match(whenCallPattern);
  if (whenCallMatch) {
    for (const raw of whenCallMatch[1].split(",")) {
      const name = raw.trim();
      if (name.length === 0 || name === "_") {
        continue;
      }
      if (/^[A-Za-z_][A-Za-z0-9_]*\??$/.test(name)) {
        bound.add(name.replace(/\?$/, ""));
      } else {
        // Named/typed param (`account: Account`) is an invalid trigger form,
        // reported separately by findInvalidTriggerIssues. Still bind the name
        // so the malformed trigger doesn't also produce a misleading
        // undefinedBinding on every body reference to it.
        const named = name.match(/^([A-Za-z_][A-Za-z0-9_]*)\s*:/);
        if (named) {
          bound.add(named[1]);
        }
      }
    }
  }

  const forPattern = /^\s*for\s+([A-Za-z_][A-Za-z0-9_]*)\s+in\s+/gm;
  for (
    let match = forPattern.exec(ruleBody);
    match;
    match = forPattern.exec(ruleBody)
  ) {
    bound.add(match[1]);
  }

  const letPattern = /^\s*let\s+([A-Za-z_][A-Za-z0-9_]*)\s*=/gm;
  for (
    let match = letPattern.exec(ruleBody);
    match;
    match = letPattern.exec(ruleBody)
  ) {
    bound.add(match[1]);
  }

  const lambdaPattern = /\b([A-Za-z_][A-Za-z0-9_]*)\s*=>/g;
  for (
    let match = lambdaPattern.exec(ruleBody);
    match;
    match = lambdaPattern.exec(ruleBody)
  ) {
    bound.add(match[1]);
  }

  const wherePattern = /\bwhere\s+([A-Za-z_][A-Za-z0-9_]*)\b/g;
  for (
    let match = wherePattern.exec(ruleBody);
    match;
    match = wherePattern.exec(ruleBody)
  ) {
    bound.add(match[1]);
  }

  return bound;
}

function isInsideDoubleQuotedStringAtIndex(
  text: string,
  index: number,
): boolean {
  const lineStart = text.lastIndexOf("\n", index) + 1;
  let inString = false;
  for (let i = lineStart; i < index; i += 1) {
    if (text[i] !== '"' || text[i - 1] === "\\") {
      continue;
    }
    inString = !inString;
  }
  return inString;
}

function isTemporalWhenClause(clause: string): boolean {
  const normalized = clause.trim();
  if (/:[^\n]*(<=|>=|<|>)\s*now\b/.test(normalized)) {
    return true;
  }
  if (/\bnow\s*[+-]\s*\d/.test(normalized)) {
    return true;
  }
  return false;
}

function buildLineStarts(text: string): number[] {
  const starts = [0];
  for (let i = 0; i < text.length; i += 1) {
    if (text[i] === "\n") {
      starts.push(i + 1);
    }
  }
  return starts;
}

/**
 * Return a copy of `text` with the *content* of `--` comments, `"…"` strings,
 * and `` `…` `` backtick literals replaced by spaces. Length, byte offsets, and
 * line breaks (`\n`) are preserved, so a finding located in the masked text
 * maps back to the same position in the original source.
 *
 * This mirrors the Rust lexer (`crates/allium-parser/src/lexer.rs`) so the
 * regex lanes stop matching keyword-shaped text the front end reads as
 * comment/string content (issue #28):
 *   - line comments run from `--` to the next `\n` (a lone `\r` does NOT end
 *     them — matching the lexer, which only breaks on `\n`);
 *   - strings honour `\` escapes and are terminated by `"` or `\n`;
 *   - backtick literals are terminated by `` ` ``, `\n`, or `\r`.
 *
 * Opening/closing delimiters (`"`, `` ` ``) and the `--` of a comment are kept,
 * so lanes that only need to detect that a string/comment is present (e.g. the
 * type-mismatch operand lanes) still see one.
 */
/**
 * Re-read a regex-captured operand from the raw source when it is a string
 * literal. The comparison lanes match on masked text, where string content is
 * blanked to spaces — distinct same-length literals look identical there
 * (`"a"` and `"b"` both become `" "`), which broke value-equality reasoning
 * (spurious `rule.neverFires`, missed `surface.impossibleWhen`). The mask
 * preserves length and offsets, so the literal's true text lives at the same
 * offsets in the raw source.
 */
function rawStringOperand(
  rawText: string,
  absoluteStart: number,
  operand: string,
): string {
  if (!operand.startsWith('"')) {
    return operand;
  }
  return rawText.slice(absoluteStart, absoluteStart + operand.length);
}

export function maskCommentsAndStrings(text: string): string {
  const out = text.split("");
  const n = text.length;
  const blank = (i: number): void => {
    if (text[i] !== "\n") {
      out[i] = " ";
    }
  };
  let i = 0;
  while (i < n) {
    const ch = text[i];
    if (ch === "-" && text[i + 1] === "-") {
      i += 2; // keep the `--`
      while (i < n && text[i] !== "\n") {
        blank(i);
        i += 1;
      }
    } else if (ch === '"') {
      i += 1; // keep the opening quote
      while (i < n && text[i] !== '"' && text[i] !== "\n") {
        if (text[i] === "\\") {
          blank(i);
          if (i + 1 < n) {
            blank(i + 1);
            i += 2;
            continue;
          }
        }
        blank(i);
        i += 1;
      }
      if (i < n && text[i] === '"') {
        i += 1; // keep the closing quote
      }
    } else if (ch === "`") {
      i += 1; // keep the opening backtick
      while (i < n && text[i] !== "`" && text[i] !== "\n" && text[i] !== "\r") {
        blank(i);
        i += 1;
      }
      if (i < n && text[i] === "`") {
        i += 1; // keep the closing backtick
      }
    } else {
      i += 1;
    }
  }
  return out.join("");
}

function offsetToPosition(
  lineStarts: number[],
  offset: number,
): { line: number; character: number } {
  let line = 0;
  let hi = lineStarts.length - 1;
  while (line <= hi) {
    const mid = Math.floor((line + hi) / 2);
    if (lineStarts[mid] <= offset) {
      if (mid === lineStarts.length - 1 || lineStarts[mid + 1] > offset) {
        return { line: mid, character: offset - lineStarts[mid] };
      }
      line = mid + 1;
    } else {
      hi = mid - 1;
    }
  }

  return { line: 0, character: offset };
}

// Literal AST variants whose type is determinable without a type system, for
// the list-literal homogeneity check. Mirrors `literal_kind` in the Rust
// analyzer; elements of any other variant (identifiers, calls, ...) have
// unknown type and are skipped so we never report a false positive.
const LIST_LITERAL_ELEMENT_KIND: Record<string, string> = {
  StringLiteral: "string",
  NumberLiteral: "number",
  BoolLiteral: "boolean",
  DurationLiteral: "duration",
  BacktickLiteral: "backtick literal",
};

/**
 * Flags list literals whose elements are of differing literal types
 * (e.g. `["a", 5]`). Walks the raw front-end AST, since the analyzer's other
 * lanes work on text/blocks and have no expression tree. Kept in parity with
 * the Rust `check_list_literal_homogeneity`.
 */
function findListLiteralHomogeneityIssues(
  text: string,
  lineStarts: number[],
): Finding[] {
  const findings: Finding[] = [];
  let module: unknown;
  try {
    module = parseAllium(text).module;
  } catch {
    return findings;
  }

  const visit = (node: unknown): void => {
    if (Array.isArray(node)) {
      for (const item of node) {
        visit(item);
      }
      return;
    }
    if (!node || typeof node !== "object") {
      return;
    }
    const obj = node as Record<string, unknown>;
    const listLit = obj.ListLiteral as
      | { span?: { start: number; end: number }; elements?: unknown[] }
      | undefined;
    if (listLit && Array.isArray(listLit.elements)) {
      let firstKind: string | undefined;
      for (const el of listLit.elements) {
        if (!el || typeof el !== "object") {
          continue;
        }
        const variant = Object.keys(el as object)[0];
        const kind = LIST_LITERAL_ELEMENT_KIND[variant];
        if (!kind) {
          continue;
        }
        if (firstKind === undefined) {
          firstKind = kind;
        } else if (firstKind !== kind) {
          const span = listLit.span ?? { start: 0, end: 0 };
          findings.push(
            rangeFinding(
              lineStarts,
              span.start,
              span.end,
              "allium.list.mixedElementTypes",
              `List literal has elements of differing types ('${firstKind}' and '${kind}'); all elements of a list must share a type.`,
              "error",
            ),
          );
          break;
        }
      }
    }
    for (const value of Object.values(obj)) {
      visit(value);
    }
  };

  visit(module);
  return findings;
}

type AstNode = Record<string, unknown>;
type TypeSchema = Map<string, Map<string, AstNode>>;

// The single variant key of an externally-tagged AST node (e.g. "ListLiteral").
function nodeVariant(node: unknown): string | undefined {
  if (!node || typeof node !== "object" || Array.isArray(node)) {
    return undefined;
  }
  return Object.keys(node as object)[0];
}

function isListType(typeExpr: unknown): boolean {
  const variant = nodeVariant(typeExpr);
  const body = (typeExpr as AstNode)?.[variant ?? ""] as AstNode | undefined;
  if (variant === "GenericType") {
    const name = body?.name as AstNode | undefined;
    const ident = name?.Ident as AstNode | undefined;
    return ident?.name === "List";
  }
  if (variant === "TypeOptional") {
    return isListType(body?.inner);
  }
  return false;
}

function baseTypeName(typeExpr: unknown): string | undefined {
  const variant = nodeVariant(typeExpr);
  const body = (typeExpr as AstNode)?.[variant ?? ""] as AstNode | undefined;
  if (variant === "Ident") {
    return body?.name as string | undefined;
  }
  if (variant === "TypeOptional") {
    return baseTypeName(body?.inner);
  }
  return undefined;
}

/**
 * Warns when a member chain in an entity or value block (an invariant or a
 * derived value) that starts from a field of the enclosing type or `this`
 * names a field the type reached so far does not declare
 * (`allium.navigation.unknownField`). Mirrors the Rust
 * `check_field_navigation`: a chain is followed only while its type is
 * certain, stopping at collections, relationships, primitives, imported
 * types, names bound by a lambda, `for` or `let`, and types with variants.
 */
function findFieldNavigationIssues(
  text: string,
  lineStarts: number[],
): Finding[] {
  const findings: Finding[] = [];
  let declarations: unknown;
  try {
    declarations = (parseAllium(text).module as unknown as AstNode).declarations;
  } catch {
    return findings;
  }
  if (!Array.isArray(declarations)) {
    return findings;
  }

  const schemas: TypeSchema = new Map();
  const hasVariants = new Set<string>();
  for (const decl of declarations) {
    const variant = (decl as AstNode)?.Variant as AstNode | undefined;
    if (variant) {
      const base = variant.base as AstNode | undefined;
      const join = base?.JoinLookup as AstNode | undefined;
      const baseName = baseTypeName(join ? join.entity : base);
      if (baseName) {
        hasVariants.add(baseName);
      }
      continue;
    }
    const block = (decl as AstNode)?.Block as AstNode | undefined;
    if (
      !block ||
      (block.kind !== "Entity" &&
        block.kind !== "ExternalEntity" &&
        block.kind !== "Value")
    ) {
      continue;
    }
    const typeName = (block.name as AstNode | undefined)?.name;
    if (typeof typeName !== "string") {
      continue;
    }
    const fields = new Map<string, AstNode>();
    for (const item of (block.items as unknown[]) ?? []) {
      const kind = (item as AstNode)?.kind as AstNode | undefined;
      const assignment = (kind?.Assignment ?? kind?.FieldWithWhen) as
        | AstNode
        | undefined;
      const fname = (assignment?.name as AstNode | undefined)?.name;
      if (typeof fname === "string") {
        fields.set(fname, assignment!.value as AstNode);
      }
    }
    schemas.set(typeName, fields);
  }

  // The deprecated plural (`Slots` for `Slot`) names a collection with
  // certainty. A bare entity name does too in value position (ALP-30), but
  // `User.created(...)` and trigger subjects such as `User.status becomes x`
  // use the same form, so it is not counted.
  const plurals = new Set<string>();
  const roots: { owner: string | undefined; items: unknown[] }[] = [];
  for (const decl of declarations) {
    const block = (decl as AstNode)?.Block as AstNode | undefined;
    const invariant = (decl as AstNode)?.Invariant as AstNode | undefined;
    if (invariant) {
      roots.push({ owner: undefined, items: [{ kind: { Clause: { value: invariant.body } } }] });
    }
    if (!block) continue;
    const name = (block.name as AstNode | undefined)?.name;
    if (
      typeof name === "string" &&
      (block.kind === "Entity" || block.kind === "ExternalEntity")
    ) {
      entityCollectionNames(name).forEach((p) => plurals.add(p));
    }
    const isType =
      block.kind === "Entity" ||
      block.kind === "ExternalEntity" ||
      block.kind === "Value";
    roots.push({
      owner: isType && typeof name === "string" ? name : undefined,
      items: (block.items as unknown[]) ?? [],
    });
  }

  for (const { owner, items } of roots) {
    const bound: string[] = [];
    for (const item of items) {
      const letItem = ((item as AstNode)?.kind as AstNode | undefined)?.Let as
        | AstNode
        | undefined;
      const name = (letItem?.name as AstNode | undefined)?.name;
      if (typeof name === "string") {
        bound.push(name);
      }
    }

    // The name and declared type of the field a chain ends at.
    const fieldDecl = (expr: unknown): [string, AstNode] | undefined => {
      const variant = nodeVariant(expr);
      const body = (expr as AstNode)?.[variant ?? ""] as AstNode | undefined;
      let from: string | undefined;
      let field: string | undefined;
      if (variant === "Ident") {
        const name = body?.name as string | undefined;
        if (!name || bound.includes(name)) {
          return undefined;
        }
        from = owner;
        field = name;
      } else if (variant === "MemberAccess" || variant === "OptionalAccess") {
        from = resolve(body?.object);
        field = (body?.field as AstNode | undefined)?.name as string | undefined;
      }
      if (!from || !field) {
        return undefined;
      }
      const type = schemas.get(from)?.get(field);
      return type ? [field, type] : undefined;
    };
    const resolve = (expr: unknown): string | undefined => {
      if (nodeVariant(expr) === "This") {
        return owner;
      }
      const target = baseTypeName(fieldDecl(expr)?.[1]);
      return target && schemas.has(target) ? target : undefined;
    };
    // Rule 14a's receiver: certainly a collection. A projection, a deprecated
    // plural entity name, or a field declared as `Set<T>`, `List<T>`, a
    // projection or a relationship that holds any number.
    const isCollection = (expr: unknown): boolean => {
      const variant = nodeVariant(expr);
      if (variant === "Where") return true;
      const decl = fieldDecl(expr);
      if (variant === "Ident" && !decl) {
        const name = ((expr as AstNode).Ident as AstNode)?.name as string;
        return !bound.includes(name) && plurals.has(name);
      }
      return (
        !!decl &&
        (isCollectionType(decl[1]) ||
          relationshipCardinality(decl[0], decl[1]) === "many")
      );
    };

    const visit = (node: unknown): void => {
      if (Array.isArray(node)) {
        node.forEach(visit);
        return;
      }
      if (!node || typeof node !== "object") {
        return;
      }
      const variant = nodeVariant(node);
      const body = (node as AstNode)[variant ?? ""] as AstNode | undefined;
      if (variant === "MemberAccess" || variant === "OptionalAccess") {
        const fieldNode = body?.field as AstNode | undefined;
        const fieldName = fieldNode?.name as string | undefined;
        const span = (fieldNode?.span ?? { start: 0, end: 0 }) as {
          start: number;
          end: number;
        };
        if (
          fieldName &&
          !BUILTIN_COLLECTION_METHODS.has(fieldName) &&
          isCollection(body?.object)
        ) {
          findings.push(
            rangeFinding(
              lineStarts,
              span.start,
              span.end,
              "allium.collection.unknownMethod",
              `'.${fieldName}' is not a built-in collection method. Use a black box function instead, such as ${fieldName}(collection, ...).`,
              "error",
            ),
          );
        }
        const type = resolve(body?.object);
        if (
          type &&
          fieldName &&
          !hasVariants.has(type) &&
          !schemas.get(type)!.has(fieldName)
        ) {
          findings.push(
            rangeFinding(
              lineStarts,
              span.start,
              span.end,
              "allium.navigation.unknownField",
              `'${fieldName}' is not a field of '${type}'.`,
              "warning",
            ),
          );
        }
        visit(body?.object);
        return;
      }
      if (variant === "Lambda") {
        const mark = bound.length;
        collectParamNames(body?.param, bound);
        visit(body?.body);
        bound.length = mark;
        return;
      }
      if (variant === "For" || variant === "ForBlock") {
        visit(body?.collection);
        const mark = bound.length;
        const binding = body?.binding as AstNode | undefined;
        const single = (binding?.Single as AstNode | undefined)?.name;
        if (typeof single === "string") {
          bound.push(single);
        }
        const destructured = binding?.Destructured as unknown[] | undefined;
        for (const id of (destructured?.[0] as unknown[]) ?? []) {
          const name = (id as AstNode)?.name;
          if (typeof name === "string") {
            bound.push(name);
          }
        }
        visit(body?.filter);
        visit(body?.body);
        visit(body?.items);
        bound.length = mark;
        return;
      }
      if (variant === "Block") {
        const mark = bound.length;
        visit(body?.items);
        bound.length = mark;
        return;
      }
      if (variant === "LetExpr") {
        visit(body?.value);
        const name = (body?.name as AstNode | undefined)?.name;
        if (typeof name === "string") {
          bound.push(name);
        }
        return;
      }
      Object.values(node as AstNode).forEach(visit);
    };

    for (const item of items) {
      const kind = (item as AstNode)?.kind as AstNode | undefined;
      if (!kind || kind.TransitionsBlock || kind.EnumVariant) continue;
      visit(kind);
    }
  }
  return findings;
}

const BUILTIN_COLLECTION_METHODS = new Set([
  "count",
  "any",
  "all",
  "first",
  "last",
  "unique",
  "add",
  "remove",
]);

/** Regular English plurals of a name (`Users`, `Addresses`, `Candidacies`). */
function entityCollectionNames(name: string): string[] {
  const out = [`${name}s`, `${name}es`];
  if (/[^aeiouAEIOU]y$/.test(name)) {
    out.push(`${name.slice(0, -1)}ies`);
  }
  return out;
}

function isCollectionType(typeExpr: unknown): boolean {
  const variant = nodeVariant(typeExpr);
  const body = (typeExpr as AstNode)?.[variant ?? ""] as AstNode | undefined;
  if (variant === "GenericType") {
    const name = ((body?.name as AstNode | undefined)?.Ident as AstNode | undefined)
      ?.name;
    return name === "Set" || name === "List";
  }
  if (variant === "TypeOptional") return isCollectionType(body?.inner);
  return variant === "Where";
}

/**
 * Points readers whose skills or references still teach the v3 plural forms
 * at the reason the checker disagrees with them.
 */
const PLURAL_FORMS_NOTE =
  "Allium no longer reads meaning from plural names (ALP-30); guidance that says otherwise predates the change.";

/** How many related entities a relationship holds. */
type Cardinality = "atMostOne" | "many" | "undecided";

/**
 * A relationship field's declared type (ALP-30). `declared` is `T?` or
 * `Set<T>`; `implicit` is a deprecated bare `T`, whose cardinality the field
 * name decides; `invalid` is any other type, such as `List<T>`.
 */
type RelationshipType =
  | {
      kind: "declared" | "implicit";
      cardinality: Cardinality;
      target: AstNode;
      source: AstNode;
    }
  | { kind: "invalid"; source: AstNode };

/** Read a field's value as a relationship, if it is one (`... with ...`). */
function relationshipType(
  field: string,
  value: unknown,
): RelationshipType | undefined {
  const withBody = (value as AstNode | undefined)?.With as AstNode | undefined;
  if (nodeVariant(value) !== "With" || !withBody) {
    return undefined;
  }
  const source = withBody.source as AstNode;
  const variant = nodeVariant(source);
  const body = source?.[variant ?? ""] as AstNode | undefined;
  if (variant === "TypeOptional" && isTypeName(body?.inner)) {
    return {
      kind: "declared",
      cardinality: "atMostOne",
      target: body!.inner as AstNode,
      source,
    };
  }
  if (variant === "GenericType") {
    const name = ((body?.name as AstNode | undefined)?.Ident as
      | AstNode
      | undefined)?.name;
    const args = (body?.args as unknown[]) ?? [];
    if (name === "Set" && args.length === 1 && isTypeName(args[0])) {
      return {
        kind: "declared",
        cardinality: "many",
        target: args[0] as AstNode,
        source,
      };
    }
  }
  if (isTypeName(source)) {
    return {
      kind: "implicit",
      cardinality: implicitCardinality(field, typeNameOf(source) ?? ""),
      target: source,
      source,
    };
  }
  return { kind: "invalid", source };
}

/** A relationship field's cardinality, if the field is a valid relationship. */
function relationshipCardinality(
  field: string,
  value: unknown,
): Cardinality | undefined {
  const rel = relationshipType(field, value);
  return rel && rel.kind !== "invalid" ? rel.cardinality : undefined;
}

function isTypeName(expr: unknown): boolean {
  const variant = nodeVariant(expr);
  return variant === "Ident" || variant === "QualifiedName";
}

/** The unqualified name of a type reference (`Slot`, `alias/Slot`). */
function typeNameOf(expr: unknown): string | undefined {
  const variant = nodeVariant(expr);
  if (variant !== "Ident" && variant !== "QualifiedName") return undefined;
  return ((expr as AstNode)[variant] as AstNode)?.name as string | undefined;
}

/** A type expression as written (`Slot`, `lib/Slot`, `List<Slot>`). */
function typeText(expr: unknown): string {
  const variant = nodeVariant(expr);
  const body = (expr as AstNode)?.[variant ?? ""] as AstNode | undefined;
  if (variant === "QualifiedName") {
    const qualifier = body?.qualifier as string | null | undefined;
    return qualifier ? `${qualifier}/${body?.name}` : String(body?.name);
  }
  if (variant === "TypeOptional") {
    return `${typeText(body?.inner)}?`;
  }
  if (variant === "GenericType") {
    const args = ((body?.args as unknown[]) ?? []).map(typeText).join(", ");
    return `${typeText(body?.name)}<${args}>`;
  }
  return typeNameOf(expr) ?? "?";
}

/**
 * The v3 reading of a bare relationship: a field named as a regular plural
 * of its target's snake_case name, or of that name's last word, is a
 * collection (`slots: InterviewSlot`); one named as the singular is at most
 * one (`slot: InterviewSlot`). Any other name is undecided.
 */
function implicitCardinality(field: string, target: string): Cardinality {
  const snake = target.replace(/(?!^)([A-Z])/g, "_$1").toLowerCase();
  const last = snake.split("_").pop() ?? snake;
  const bases = [snake, last];
  if (bases.some((base) => entityCollectionNames(base).includes(field))) {
    return "many";
  }
  if (bases.includes(field)) {
    return "atMostOne";
  }
  return "undecided";
}

/** The span of an externally tagged expression node. */
function exprSpan(expr: unknown): { start: number; end: number } {
  const variant = nodeVariant(expr);
  const span = ((expr as AstNode)?.[variant ?? ""] as AstNode | undefined)
    ?.span as { start: number; end: number } | undefined;
  return span ?? { start: 0, end: 0 };
}

function parseDeclarations(text: string): unknown[] | undefined {
  try {
    const declarations = (parseAllium(text).module as unknown as AstNode)
      .declarations;
    return Array.isArray(declarations) ? declarations : undefined;
  } catch {
    return undefined;
  }
}

/**
 * Relationship fields in entities, external entities and variants, including
 * the reverse form `Other.field: R with p`.
 */
function collectRelationshipFields(
  declarations: unknown[],
): { name: string; rel: RelationshipType }[] {
  const out: { name: string; rel: RelationshipType }[] = [];
  for (const decl of declarations) {
    const block = (decl as AstNode)?.Block as AstNode | undefined;
    const variant = (decl as AstNode)?.Variant as AstNode | undefined;
    let items: unknown[] = [];
    if (block && (block.kind === "Entity" || block.kind === "ExternalEntity")) {
      items = (block.items as unknown[]) ?? [];
    } else if (variant) {
      items = (variant.items as unknown[]) ?? [];
    }
    for (const item of items) {
      const kind = (item as AstNode)?.kind as AstNode | undefined;
      let name: string | undefined;
      let value: unknown;
      const assignment = kind?.Assignment as AstNode | undefined;
      const path = kind?.PathAssignment as AstNode | undefined;
      if (assignment) {
        name = (assignment.name as AstNode | undefined)?.name as string;
        value = assignment.value;
      } else if (path && nodeVariant(path.path) === "MemberAccess") {
        const access = (path.path as AstNode).MemberAccess as AstNode;
        name = (access.field as AstNode | undefined)?.name as string;
        value = path.value;
      }
      if (typeof name !== "string") continue;
      const rel = relationshipType(name, value);
      if (rel) out.push({ name, rel });
    }
  }
  return out;
}

/**
 * A capitalised name in value position that is not declared: the deprecated
 * plural of `entity`, or, without one, an unknown name in a collection
 * position.
 */
interface CollectionNameSite {
  name: string;
  entity?: string;
  start: number;
  end: number;
}

function collectCollectionNameSites(
  declarations: unknown[],
): CollectionNameSite[] {
  const declaredKinds = new Set([
    "Entity",
    "ExternalEntity",
    "Value",
    "Enum",
    "Actor",
    "Contract",
  ]);
  const declared = new Set<string>();
  const pluralOf = new Map<string, string>();
  for (const decl of declarations) {
    const block = (decl as AstNode)?.Block as AstNode | undefined;
    const variant = (decl as AstNode)?.Variant as AstNode | undefined;
    const name = ((block ?? variant)?.name as AstNode | undefined)?.name;
    if (typeof name !== "string") continue;
    if (variant || declaredKinds.has(block!.kind as string)) {
      declared.add(name);
    }
    if (block && (block.kind === "Entity" || block.kind === "ExternalEntity")) {
      for (const plural of entityCollectionNames(name)) {
        if (!pluralOf.has(plural)) pluralOf.set(plural, name);
      }
    }
  }

  const out: CollectionNameSite[] = [];
  // `collection` marks a position that must hold a collection, where an
  // undeclared capitalised name can only be a misspelt or irregularly
  // pluralised entity.
  const expr = (node: unknown, collection: boolean): void => {
    if (Array.isArray(node)) {
      node.forEach((child) => expr(child, false));
      return;
    }
    if (!node || typeof node !== "object") return;
    const variant = nodeVariant(node);
    const body = (node as AstNode)[variant ?? ""] as AstNode | undefined;
    switch (variant) {
      case "Ident": {
        const name = body?.name as string | undefined;
        const span = body?.span as { start: number; end: number } | undefined;
        if (!name || !span || !/^[A-Z]/.test(name) || declared.has(name)) {
          return;
        }
        const entity = pluralOf.get(name);
        if (entity || collection) {
          out.push({ name, entity, start: span.start, end: span.end });
        }
        return;
      }
      // A call's head names a trigger or function, not a collection.
      case "Call": {
        if (nodeVariant(body?.function) !== "Ident") expr(body?.function, false);
        for (const arg of (body?.args as AstNode[]) ?? []) {
          expr(
            arg?.Positional ?? (arg?.Named as AstNode | undefined)?.value,
            false,
          );
        }
        return;
      }
      case "MemberAccess":
      case "OptionalAccess": {
        const field = (body?.field as AstNode | undefined)?.name as string;
        expr(body?.object, BUILTIN_COLLECTION_METHODS.has(field));
        return;
      }
      case "For":
        expr(body?.collection, true);
        expr(body?.filter, false);
        expr(body?.body, false);
        return;
      case "Where":
        expr(body?.source, true);
        expr(body?.condition, false);
        return;
      // A relationship's target is a type, checked as one elsewhere.
      case "With":
        expr(body?.predicate, false);
        return;
      case "In":
      case "NotIn":
        expr(body?.element, false);
        expr(body?.collection, true);
        return;
      default:
        Object.values(node as AstNode).forEach((child) => expr(child, false));
    }
  };
  const items = (list: unknown): void => {
    for (const item of (list as AstNode[]) ?? []) {
      const kind = item?.kind as AstNode | undefined;
      const variant = nodeVariant(kind);
      const body = kind?.[variant ?? ""] as AstNode | undefined;
      switch (variant) {
        case "Clause":
        case "Assignment":
        case "ParamAssignment":
        case "Let":
        case "PathAssignment":
        case "FieldWithWhen":
          expr(body?.value, false);
          break;
        case "InvariantBlock":
          expr(body?.body, false);
          break;
        case "ForBlock":
          expr(body?.collection, true);
          expr(body?.filter, false);
          items(body?.items);
          break;
        case "IfBlock":
          for (const branch of (body?.branches as AstNode[]) ?? []) {
            expr(branch?.condition, false);
            items(branch?.items);
          }
          items(body?.else_items);
          break;
      }
    }
  };
  for (const decl of declarations) {
    const block = (decl as AstNode)?.Block as AstNode | undefined;
    const variant = (decl as AstNode)?.Variant as AstNode | undefined;
    const invariant = (decl as AstNode)?.Invariant as AstNode | undefined;
    if (block) items(block.items);
    else if (variant) items(variant.items);
    else if (invariant) expr(invariant.body, false);
  }
  return out;
}

function collectParamNames(param: unknown, out: string[]): void {
  if (Array.isArray(param)) {
    param.forEach((p) => collectParamNames(p, out));
    return;
  }
  if (!param || typeof param !== "object") {
    return;
  }
  const ident = (param as AstNode).Ident as AstNode | undefined;
  if (typeof ident?.name === "string") {
    out.push(ident.name);
    return;
  }
  Object.values(param as AstNode).forEach((v) => collectParamNames(v, out));
}

/**
 * Warns when a named argument of a local `Entity.created(...)` call in a rule
 * names a field the entity (or, for a variant, the variant or its base) does
 * not declare (`allium.created.unknownField`). Mirrors the Rust
 * `check_created_field_names`. Qualified creations are skipped.
 */
function findCreatedFieldNameIssues(
  text: string,
  lineStarts: number[],
): Finding[] {
  const findings: Finding[] = [];
  let declarations: unknown;
  try {
    declarations = (parseAllium(text).module as unknown as AstNode).declarations;
  } catch {
    return findings;
  }
  if (!Array.isArray(declarations)) {
    return findings;
  }

  const fieldNamesOf = (items: unknown[]): string[] =>
    items.flatMap((item) => {
      const kind = (item as AstNode)?.kind as AstNode | undefined;
      const assignment = (kind?.Assignment ?? kind?.FieldWithWhen) as
        | AstNode
        | undefined;
      const name = (assignment?.name as AstNode | undefined)?.name;
      return typeof name === "string" ? [name] : [];
    });
  const identName = (node: unknown): string | undefined => {
    const ident = (node as AstNode | undefined)?.Ident as AstNode | undefined;
    return typeof ident?.name === "string" ? ident.name : undefined;
  };

  const schemas = new Map<string, Set<string>>();
  const rules: AstNode[] = [];
  for (const decl of declarations) {
    const block = (decl as AstNode)?.Block as AstNode | undefined;
    if (!block) {
      continue;
    }
    if (block.kind === "Rule") {
      rules.push(block);
      continue;
    }
    if (
      block.kind !== "Entity" &&
      block.kind !== "ExternalEntity" &&
      block.kind !== "Value"
    ) {
      continue;
    }
    const typeName = (block.name as AstNode | undefined)?.name;
    if (typeof typeName === "string") {
      schemas.set(typeName, new Set(fieldNamesOf((block.items as unknown[]) ?? [])));
    }
  }
  // `variant V : Base { f: T }` parses its body as a lookup on the base.
  for (const decl of declarations) {
    const variant = (decl as AstNode)?.Variant as AstNode | undefined;
    const name = (variant?.name as AstNode | undefined)?.name;
    if (!variant || typeof name !== "string") {
      continue;
    }
    const join = (variant.base as AstNode | undefined)?.JoinLookup as
      | AstNode
      | undefined;
    const base = join ? identName(join.entity) : identName(variant.base);
    const fields = new Set(base ? (schemas.get(base) ?? []) : []);
    for (const f of (join?.fields as unknown[]) ?? []) {
      const fname = ((f as AstNode)?.field as AstNode | undefined)?.name;
      if (typeof fname === "string") {
        fields.add(fname);
      }
    }
    for (const fname of fieldNamesOf((variant.items as unknown[]) ?? [])) {
      fields.add(fname);
    }
    schemas.set(name, fields);
  }

  const visit = (node: unknown): void => {
    if (Array.isArray(node)) {
      node.forEach(visit);
      return;
    }
    if (!node || typeof node !== "object") {
      return;
    }
    const call = (node as AstNode).Call as AstNode | undefined;
    const member = (call?.function as AstNode | undefined)?.MemberAccess as
      | AstNode
      | undefined;
    const entity = identName(member?.object);
    const fields = entity ? schemas.get(entity) : undefined;
    if (
      call &&
      fields &&
      (member?.field as AstNode | undefined)?.name === "created"
    ) {
      for (const arg of (call.args as unknown[]) ?? []) {
        const nameNode = ((arg as AstNode)?.Named as AstNode | undefined)
          ?.name as AstNode | undefined;
        const fieldName = nameNode?.name;
        if (typeof fieldName === "string" && !fields.has(fieldName)) {
          const span = (nameNode?.span ?? { start: 0, end: 0 }) as {
            start: number;
            end: number;
          };
          findings.push(
            rangeFinding(
              lineStarts,
              span.start,
              span.end,
              "allium.created.unknownField",
              `.created() sets field '${fieldName}' which is not declared on '${entity}'.`,
              "warning",
            ),
          );
        }
      }
    }
    Object.values(node as AstNode).forEach(visit);
  };
  rules.forEach((rule) => visit(rule.items));
  return findings;
}

/**
 * Validates `default Type x = { ... }` literals against the declared schema of
 * local entity/value types. Catches drift (`allium.default.unknownField`) and
 * rule 14c (`allium.list.emptyListNoElementType`, an empty `[]` whose target
 * field is not a `List<T>`), recursing into nested object literals. Mirrors the
 * Rust `check_default_field_schemas`. Qualified (imported) types are skipped —
 * their schema is not visible to this single-module pass.
 */
function findDefaultFieldSchemaIssues(
  text: string,
  lineStarts: number[],
): Finding[] {
  const findings: Finding[] = [];
  let declarations: unknown;
  try {
    declarations = (parseAllium(text).module as unknown as AstNode).declarations;
  } catch {
    return findings;
  }
  if (!Array.isArray(declarations)) {
    return findings;
  }

  const schemas: TypeSchema = new Map();
  for (const decl of declarations) {
    const block = (decl as AstNode)?.Block as AstNode | undefined;
    if (!block) {
      continue;
    }
    if (
      block.kind !== "Entity" &&
      block.kind !== "ExternalEntity" &&
      block.kind !== "Value"
    ) {
      continue;
    }
    const typeName = (block.name as AstNode | undefined)?.name as
      | string
      | undefined;
    if (!typeName) {
      continue;
    }
    const fields = new Map<string, AstNode>();
    for (const item of (block.items as unknown[]) ?? []) {
      const kind = (item as AstNode)?.kind as AstNode | undefined;
      const assignment = (kind?.Assignment ?? kind?.FieldWithWhen) as
        | AstNode
        | undefined;
      if (assignment) {
        const fname = (assignment.name as AstNode | undefined)?.name as
          | string
          | undefined;
        if (fname) {
          fields.set(fname, assignment.value as AstNode);
        }
      }
    }
    schemas.set(typeName, fields);
  }

  const validate = (fields: unknown[], typeName: string): void => {
    const schema = schemas.get(typeName);
    if (!schema) {
      return;
    }
    for (const field of fields) {
      const nameNode = (field as AstNode)?.name as AstNode | undefined;
      const fieldName = nameNode?.name as string | undefined;
      if (!fieldName) {
        continue;
      }
      const fieldType = schema.get(fieldName);
      if (!fieldType) {
        const span = (nameNode?.span ?? { start: 0, end: 0 }) as {
          start: number;
          end: number;
        };
        findings.push(
          rangeFinding(
            lineStarts,
            span.start,
            span.end,
            "allium.default.unknownField",
            `Default sets field '${fieldName}' which is not declared on '${typeName}'.`,
            "error",
          ),
        );
        continue;
      }
      const value = (field as AstNode).value;
      const valueVariant = nodeVariant(value);
      if (valueVariant === "ListLiteral") {
        const listBody = (value as AstNode).ListLiteral as AstNode;
        const elements = (listBody.elements as unknown[]) ?? [];
        if (elements.length === 0 && !isListType(fieldType)) {
          const span = (listBody.span ?? { start: 0, end: 0 }) as {
            start: number;
            end: number;
          };
          findings.push(
            rangeFinding(
              lineStarts,
              span.start,
              span.end,
              "allium.list.emptyListNoElementType",
              `Empty list literal has no inferable element type: target field '${fieldName}' is not a List<T>.`,
              "error",
            ),
          );
        }
      } else if (valueVariant === "ObjectLiteral") {
        const nestedType = baseTypeName(fieldType);
        if (nestedType) {
          const nestedFields =
            ((value as AstNode).ObjectLiteral as AstNode).fields ?? [];
          validate(nestedFields as unknown[], nestedType);
        }
      }
    }
  };

  for (const decl of declarations) {
    const def = (decl as AstNode)?.Default as AstNode | undefined;
    if (!def || def.type_alias) {
      continue;
    }
    const typeName = (def.type_name as AstNode | undefined)?.name as
      | string
      | undefined;
    const value = def.value as AstNode | undefined;
    if (!typeName || nodeVariant(value) !== "ObjectLiteral") {
      continue;
    }
    const fields = ((value as AstNode).ObjectLiteral as AstNode).fields ?? [];
    validate(fields as unknown[], typeName);
  }

  return findings;
}

function rangeFinding(
  lineStarts: number[],
  startOffset: number,
  endOffset: number,
  code: string,
  message: string,
  severity: FindingSeverity,
): Finding {
  return {
    code,
    message,
    severity,
    start: offsetToPosition(lineStarts, startOffset),
    end: offsetToPosition(lineStarts, endOffset),
  };
}

/**
 * Map Rust front-end parse diagnostics into analyzer findings. Previously the
 * WASM parse result's `diagnostics` were discarded, so malformed input
 * produced zero parse errors in the extension, LSP, and `check.js` while
 * `allium check` reported them. Surfacing them here closes that gap (issue #25).
 *
 * Parse diagnostics carry no code in the Rust output, so we synthesise one per
 * severity to keep suppression, baselines, and SARIF rule descriptors working.
 */
function parseDiagnosticsToFindings(
  diagnostics: WasmDiagnostic[],
  lineStarts: number[],
): Finding[] {
  return diagnostics.map((diagnostic) => {
    const isError = diagnostic.severity === "Error";
    return rangeFinding(
      lineStarts,
      diagnostic.span.start,
      diagnostic.span.end,
      isError ? "allium.parse.error" : "allium.parse.warning",
      diagnostic.message,
      isError ? "error" : "warning",
    );
  });
}

function findSurfaceActorLinkIssues(
  _text: string,
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const actorNames = new Set(
    blocks.filter((block) => block.kind === "actor").map((block) => block.name),
  );
  const surfaceBlocks = blocks.filter((block) => block.kind === "surface");
  const referencedActors = new Set<string>();
  const forPattern =
    /^\s*(?:facing|for)\s+[A-Za-z_][A-Za-z0-9_]*\s*:\s*([A-Za-z_][A-Za-z0-9_]*)\s*$/m;

  for (const surface of surfaceBlocks) {
    const match = surface.body.match(forPattern);
    if (!match) {
      continue;
    }
    const actorName = match[1];
    referencedActors.add(actorName);
    if (!actorNames.has(actorName)) {
      const lineOffset =
        surface.bodyStartOffset + surface.body.indexOf(match[0]);
      findings.push(
        rangeFinding(
          lineStarts,
          lineOffset,
          lineOffset + match[0].length,
          "allium.surface.missingActor",
          `Surface '${surface.name}' references actor '${actorName}' which is not declared locally.`,
          "warning",
        ),
      );
    }
  }

  for (const actor of blocks.filter((block) => block.kind === "actor")) {
    if (referencedActors.has(actor.name)) {
      continue;
    }
    findings.push(
      rangeFinding(
        lineStarts,
        actor.nameStartOffset,
        actor.nameStartOffset + actor.name.length,
        "allium.actor.unused",
        `Actor '${actor.name}' is not referenced by any local surface.`,
        "info",
      ),
    );
  }

  return findings;
}

function findSurfaceRelatedIssues(
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const surfaceBlocks = blocks.filter((block) => block.kind === "surface");
  const knownSurfaceNames = new Set(
    surfaceBlocks.map((surface) => surface.name),
  );

  for (const surface of surfaceBlocks) {
    const relatedRefs = parseRelatedReferences(surface.body);
    for (const ref of relatedRefs) {
      if (knownSurfaceNames.has(ref.name)) {
        continue;
      }
      const offset = surface.bodyStartOffset + ref.offsetInBody;
      findings.push(
        rangeFinding(
          lineStarts,
          offset,
          offset + ref.name.length,
          "allium.surface.relatedUndefined",
          `Surface '${surface.name}' references unknown related surface '${ref.name}'.`,
          "error",
        ),
      );
    }
  }

  return findings;
}

function findSurfaceBindingUsageIssues(
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const surfaceBlocks = blocks.filter((block) => block.kind === "surface");

  for (const surface of surfaceBlocks) {
    const body = surface.body;
    const forMatch = body.match(
      /^\s*(?:facing|for)\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*[A-Za-z_][A-Za-z0-9_]*(?:\s+with\s+.+)?\s*$/m,
    );
    const contextMatch = body.match(
      /^\s*context\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*[A-Za-z_][A-Za-z0-9_]*(?:\s+with\s+.+)?\s*$/m,
    );
    const bindings = [
      ...(forMatch
        ? [{ name: forMatch[1], sourcePattern: "(?:facing|for)", sourceLabel: "for", line: forMatch[0] }]
        : []),
      ...(contextMatch
        ? [{ name: contextMatch[1], sourcePattern: "context", sourceLabel: "context", line: contextMatch[0] }]
        : []),
    ];

    for (const binding of bindings) {
      if (binding.name === "_") {
        continue;
      }
      const usagePattern = new RegExp(
        `\\b${escapeRegex(binding.name)}\\b`,
        "g",
      );
      const matches = [...body.matchAll(usagePattern)];
      if (matches.length > 1) {
        continue;
      }

      const linePattern = new RegExp(
        `^\\s*${binding.sourcePattern}\\s+${escapeRegex(binding.name)}\\s*:`,
        "m",
      );
      const lineMatch = body.match(linePattern);
      if (!lineMatch) {
        continue;
      }
      const offsetInBody = body.indexOf(lineMatch[0]);
      const absoluteOffset =
        surface.bodyStartOffset +
        offsetInBody +
        lineMatch[0].indexOf(binding.name);
      findings.push(
        rangeFinding(
          lineStarts,
          absoluteOffset,
          absoluteOffset + binding.name.length,
          "allium.surface.unusedBinding",
          `Surface '${surface.name}' binding '${binding.name}' from '${binding.sourceLabel}' is not used in the surface body.`,
          "warning",
        ),
      );
    }
  }

  return findings;
}

function findSurfacePathAndIterationIssues(
  text: string,
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const schemas = collectTypeSchemas(text);
  const surfaces = blocks.filter((block) => block.kind === "surface");

  for (const surface of surfaces) {
    const bindings = collectSurfaceBindingTypes(surface.body);
    const pathPattern = /\b([a-z_][a-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+)\b/g;
    for (
      let path = pathPattern.exec(surface.body);
      path;
      path = pathPattern.exec(surface.body)
    ) {
      if (isCommentLineAtIndex(surface.body, path.index)) {
        continue;
      }
      if (isInsideDoubleQuotedStringAtIndex(surface.body, path.index)) {
        continue;
      }
      const value = path[1];
      const parts = value.split(".");
      const root = parts[0];
      const rootType = bindings.get(root);
      if (!rootType) {
        continue;
      }
      if (!isReachablePath(parts, rootType, schemas)) {
        const offset = surface.bodyStartOffset + path.index;
        findings.push(
          rangeFinding(
            lineStarts,
            offset,
            offset + value.length,
            "allium.surface.undefinedPath",
            `Surface '${surface.name}' references unknown path '${value}'.`,
            "error",
          ),
        );
      }
    }

    const iterationPattern =
      /^\s*for\s+([A-Za-z_][A-Za-z0-9_]*)\s+in\s+([A-Za-z_][A-Za-z0-9_.]*)\s*:/gm;
    for (
      let iter = iterationPattern.exec(surface.body);
      iter;
      iter = iterationPattern.exec(surface.body)
    ) {
      const collectionExpr = iter[2];
      const resolved = resolvePathType(
        collectionExpr.split("."),
        bindings,
        schemas,
      );
      if (resolved && resolved.isCollection) {
        bindings.set(iter[1], resolved.baseType ?? resolved.typeName);
        continue;
      }
      const offset =
        surface.bodyStartOffset + iter.index + iter[0].indexOf(collectionExpr);
      findings.push(
        rangeFinding(
          lineStarts,
          offset,
          offset + collectionExpr.length,
          "allium.surface.nonCollectionIteration",
          `Surface '${surface.name}' iterates over '${collectionExpr}', which is not known to be a collection.`,
          "error",
        ),
      );
    }
  }

  return findings;
}

function findSurfaceRuleCoverageIssues(
  _text: string,
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const ruleSuffixes = collectRulePathSuffixes(blocks);
  const surfaces = blocks.filter((block) => block.kind === "surface");
  const pathPattern = /\b([a-z_][a-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+)\b/g;

  for (const surface of surfaces) {
    const bindings = collectSurfaceBindingTypes(surface.body);
    for (
      let path = pathPattern.exec(surface.body);
      path;
      path = pathPattern.exec(surface.body)
    ) {
      if (isCommentLineAtIndex(surface.body, path.index)) {
        continue;
      }
      const value = path[1];
      const parts = value.split(".");
      if (!bindings.has(parts[0])) {
        continue;
      }
      const suffix = parts.slice(1).join(".");
      if (suffix.length === 0) {
        continue;
      }
      const covered = [...ruleSuffixes].some(
        (ruleSuffix) =>
          suffix === ruleSuffix ||
          suffix.endsWith(`.${ruleSuffix}`) ||
          ruleSuffix.endsWith(`.${suffix}`),
      );
      if (covered) {
        continue;
      }
      const offset = surface.bodyStartOffset + path.index;
      findings.push(
        rangeFinding(
          lineStarts,
          offset,
          offset + value.length,
          "allium.surface.unusedPath",
          `Surface '${surface.name}' path '${value}' is not observed in rule field references.`,
          "info",
        ),
      );
    }
  }

  return findings;
}

function findSurfaceImpossibleWhenIssues(
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
  rawText: string,
): Finding[] {
  const findings: Finding[] = [];
  const surfaces = blocks.filter((block) => block.kind === "surface");
  const whenPattern = /\bwhen\s+(.+)$/;
  const comparisonPattern =
    /([A-Za-z_][A-Za-z0-9_.]*)\s*=\s*("[^"]*"|[a-z_][a-z0-9_]*|-?\d+(?:\.\d+)?)/g;

  for (const surface of surfaces) {
    let cursor = 0;
    while (cursor < surface.body.length) {
      const lineEnd = surface.body.indexOf("\n", cursor);
      const end = lineEnd >= 0 ? lineEnd : surface.body.length;
      const line = surface.body.slice(cursor, end);
      const whenMatch = line.match(whenPattern);
      if (!whenMatch) {
        cursor = end + 1;
        continue;
      }

      const condition = whenMatch[1];
      // The condition group is anchored at the end of the when-match; track
      // its offset in the (masked) body so string operands can be re-read from
      // the raw source at the same offsets (the mask is length-preserving).
      const conditionStart =
        surface.bodyStartOffset +
        cursor +
        (whenMatch.index ?? 0) +
        whenMatch[0].length -
        condition.length;
      const equalsByExpr = new Map<string, Set<string>>();
      comparisonPattern.lastIndex = 0;
      for (
        let cmp = comparisonPattern.exec(condition);
        cmp;
        cmp = comparisonPattern.exec(condition)
      ) {
        const expr = cmp[1];
        const valueStart =
          conditionStart + cmp.index + cmp[0].length - cmp[2].length;
        const value = rawStringOperand(rawText, valueStart, cmp[2]);
        const set = equalsByExpr.get(expr) ?? new Set<string>();
        set.add(value);
        equalsByExpr.set(expr, set);
      }

      const contradictory = [...equalsByExpr.values()].some(
        (set) => set.size > 1,
      );
      if (contradictory) {
        const offset =
          surface.bodyStartOffset + cursor + line.indexOf(whenMatch[0]);
        findings.push(
          rangeFinding(
            lineStarts,
            offset,
            offset + whenMatch[0].length,
            "allium.surface.impossibleWhen",
            `Surface '${surface.name}' has a 'when' condition that appears contradictory and may never be true.`,
            "warning",
          ),
        );
      }

      cursor = end + 1;
    }
  }
  return findings;
}

function findSurfaceNamedBlockUniquenessIssues(
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const surfaces = blocks.filter((block) => block.kind === "surface");
  for (const surface of surfaces) {
    findings.push(
      ...findDuplicateNamedSurfaceBlocks(
        surface,
        lineStarts,
        "requires",
        "allium.surface.duplicateRequiresBlock",
      ),
    );
    findings.push(
      ...findDuplicateNamedSurfaceBlocks(
        surface,
        lineStarts,
        "provides",
        "allium.surface.duplicateProvidesBlock",
      ),
    );
  }
  return findings;
}

function findSurfaceRequiresDeferredHintIssues(
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
  text: string,
): Finding[] {
  const findings: Finding[] = [];
  const deferredNames = new Set<string>();
  const deferredPattern = /^\s*deferred\s+([A-Za-z_][A-Za-z0-9_./]*)\b/gm;
  for (
    let deferred = deferredPattern.exec(text);
    deferred;
    deferred = deferredPattern.exec(text)
  ) {
    const name = deferred[1];
    deferredNames.add(name);
    // A module-qualified name (`billing/InvoiceWorkflow`) hints the unqualified
    // workflow too: surface requires clauses always use the bare name (#26).
    const qualifierEnd = name.lastIndexOf("/");
    if (qualifierEnd >= 0) {
      deferredNames.add(name.slice(qualifierEnd + 1));
    }
  }

  const surfaces = blocks.filter((block) => block.kind === "surface");
  const requiresPattern = /^\s*requires\s+([A-Za-z_][A-Za-z0-9_]*)\s*:/gm;
  for (const surface of surfaces) {
    for (
      let match = requiresPattern.exec(surface.body);
      match;
      match = requiresPattern.exec(surface.body)
    ) {
      const requiresName = match[1];
      const hasDeferredHint = [...deferredNames].some(
        (name) => name === requiresName || name.endsWith(`.${requiresName}`),
      );
      if (hasDeferredHint) {
        continue;
      }
      const offset =
        surface.bodyStartOffset + match.index + match[0].indexOf(requiresName);
      findings.push(
        rangeFinding(
          lineStarts,
          offset,
          offset + requiresName.length,
          "allium.surface.requiresWithoutDeferred",
          `Named requires block '${requiresName}' in surface '${surface.name}' has no matching deferred specification hint.`,
          "warning",
        ),
      );
    }
  }

  return findings;
}

function findSurfaceProvidesTriggerIssues(
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
  text: string,
): Finding[] {
  const findings: Finding[] = [];
  const knownExternalTriggers = collectExternalStimulusTriggers(text);
  const surfaces = blocks.filter((block) => block.kind === "surface");
  for (const surface of surfaces) {
    const providesCalls = parseProvidesTriggerCalls(surface.body);
    for (const call of providesCalls) {
      if (knownExternalTriggers.has(call.name)) {
        continue;
      }
      const offset = surface.bodyStartOffset + call.offsetInBody;
      findings.push(
        rangeFinding(
          lineStarts,
          offset,
          offset + call.name.length,
          "allium.surface.undefinedProvidesTrigger",
          `Surface '${surface.name}' provides trigger '${call.name}' which is not defined as an external stimulus rule trigger.`,
          "error",
        ),
      );
    }
  }
  return findings;
}

function collectExternalStimulusTriggers(text: string): Set<string> {
  const out = new Set<string>();
  const rulePattern = /^\s*rule\s+[A-Za-z_][A-Za-z0-9_]*\s*\{([\s\S]*?)^\s*}/gm;
  for (let rule = rulePattern.exec(text); rule; rule = rulePattern.exec(text)) {
    const body = rule[1];
    const whenLine = body.match(/^\s*when\s*:\s*(.+)$/m);
    if (!whenLine) {
      continue;
    }
    const trigger = whenLine[1].trim();
    if (
      trigger.includes(":") ||
      /\b(becomes|<=|>=|<|>|and|or|if|exists)\b/.test(trigger)
    ) {
      continue;
    }
    const callMatch = trigger.match(/^([A-Za-z_][A-Za-z0-9_]*)\s*\(/);
    if (callMatch) {
      out.add(callMatch[1]);
    }
  }
  return out;
}

function parseProvidesTriggerCalls(
  body: string,
): Array<{ name: string; offsetInBody: number }> {
  const calls: Array<{ name: string; offsetInBody: number }> = [];
  const sectionPattern = /^(\s*)provides\s*:\s*$/gm;
  for (
    let section = sectionPattern.exec(body);
    section;
    section = sectionPattern.exec(body)
  ) {
    const baseIndent = (section[1] ?? "").length;
    let cursor = section.index + section[0].length + 1;
    while (cursor < body.length) {
      const lineEnd = body.indexOf("\n", cursor);
      const end = lineEnd >= 0 ? lineEnd : body.length;
      const line = body.slice(cursor, end);
      const trimmed = line.trim();
      const indent = (line.match(/^\s*/) ?? [""])[0].length;

      if (trimmed.length === 0) {
        cursor = end + 1;
        continue;
      }
      if (indent <= baseIndent) {
        break;
      }
      const callMatch = line.match(/([A-Za-z_][A-Za-z0-9_]*)\s*\(/);
      if (callMatch) {
        calls.push({
          name: callMatch[1],
          offsetInBody: cursor + line.indexOf(callMatch[1]),
        });
      }
      cursor = end + 1;
    }
  }
  return calls;
}

/**
 * Command name → positional parameter entity types, from surface `provides:`
 * declarations like `Cancel(admin, sub: Subscription)`. Rule `when:` parameters
 * are positional-only, so this is the only place their entity type is declared.
 */
function collectCommandParamTypes(
  blocks: ReturnType<typeof parseAlliumBlocks>,
  statusByEntity: Map<string, Set<string>>,
): Map<string, Array<string | undefined>> {
  const result = new Map<string, Array<string | undefined>>();
  const callPattern = /([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)/;
  for (const surface of blocks.filter((block) => block.kind === "surface")) {
    const sectionPattern = /^(\s*)provides\s*:\s*$/gm;
    for (
      let section = sectionPattern.exec(surface.body);
      section;
      section = sectionPattern.exec(surface.body)
    ) {
      const baseIndent = (section[1] ?? "").length;
      let cursor = section.index + section[0].length + 1;
      while (cursor < surface.body.length) {
        const lineEnd = surface.body.indexOf("\n", cursor);
        const end = lineEnd >= 0 ? lineEnd : surface.body.length;
        const line = surface.body.slice(cursor, end);
        const trimmed = line.trim();
        const indent = (line.match(/^\s*/) ?? [""])[0].length;
        if (trimmed.length === 0) {
          cursor = end + 1;
          continue;
        }
        if (indent <= baseIndent) {
          break;
        }
        const call = line.match(callPattern);
        if (call) {
          const params = call[2].split(",").map((arg) => {
            const typed = arg
              .trim()
              .match(/^[a-z_][a-z0-9_]*\s*:\s*([A-Z][A-Za-z0-9_]*)$/);
            return typed && statusByEntity.has(typed[1]) ? typed[1] : undefined;
          });
          if (params.some((param) => param !== undefined)) {
            result.set(call[1], params);
          }
        }
        cursor = end + 1;
      }
    }
  }
  return result;
}

/**
 * Augment a rule's binding types with the surface-declared parameter types of
 * the command it subscribes to, matched positionally against the rule's
 * `when:` arguments. Explicit binding types already collected win.
 */
function augmentBindingTypesFromCommands(
  ruleBody: string,
  commandParamTypes: Map<string, Array<string | undefined>>,
  bindingTypes: Map<string, string>,
): void {
  const whenCall = ruleBody.match(
    /^\s*when\s*:\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)/m,
  );
  if (!whenCall) {
    return;
  }
  const params = commandParamTypes.get(whenCall[1]);
  if (!params) {
    return;
  }
  const args = whenCall[2].split(",").map((arg) => arg.trim());
  for (let i = 0; i < args.length && i < params.length; i++) {
    const entity = params[i];
    if (!entity || !/^[a-z_][a-z0-9_]*$/.test(args[i])) {
      continue;
    }
    if (!bindingTypes.has(args[i])) {
      bindingTypes.set(args[i], entity);
    }
  }
}

function findUnusedEntityIssues(text: string, lineStarts: number[]): Finding[] {
  const findings: Finding[] = [];
  const entityPattern =
    /^\s*(?:external\s+)?entity\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/gm;
  for (
    let match = entityPattern.exec(text);
    match;
    match = entityPattern.exec(text)
  ) {
    const name = match[1];
    // The entity's name, or its deprecated plural (ALP-30), counts as a use.
    const usagePattern = new RegExp(
      `\\b(?:${[name, ...entityCollectionNames(name)].map(escapeRegex).join("|")})\\b`,
      "g",
    );
    let count = 0;
    for (
      let usage = usagePattern.exec(text);
      usage;
      usage = usagePattern.exec(text)
    ) {
      if (isCommentLineAtIndex(text, usage.index)) {
        continue;
      }
      count += 1;
    }
    if (count > 1) {
      continue;
    }
    const offset = match.index + match[0].indexOf(name);
    findings.push(
      rangeFinding(
        lineStarts,
        offset,
        offset + name.length,
        "allium.entity.unused",
        `Entity '${name}' is declared but not referenced elsewhere in this specification.`,
        "warning",
      ),
    );
  }
  return findings;
}

function findUnusedNamedDefinitionIssues(
  text: string,
  lineStarts: number[],
): Finding[] {
  const findings: Finding[] = [];
  const definitions: Array<{ kind: string; name: string; offset: number }> = [];

  const valuePattern = /^\s*value\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/gm;
  for (
    let match = valuePattern.exec(text);
    match;
    match = valuePattern.exec(text)
  ) {
    const name = match[1];
    definitions.push({
      kind: "value",
      name,
      offset: match.index + match[0].indexOf(name),
    });
  }

  const enumPattern = /^\s*enum\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/gm;
  for (
    let match = enumPattern.exec(text);
    match;
    match = enumPattern.exec(text)
  ) {
    const name = match[1];
    definitions.push({
      kind: "enum",
      name,
      offset: match.index + match[0].indexOf(name),
    });
  }

  const defaultPattern =
    /^\s*default\s+[A-Za-z_][A-Za-z0-9_]*(?:\s+([A-Za-z_][A-Za-z0-9_]*))?\s*=/gm;
  for (
    let match = defaultPattern.exec(text);
    match;
    match = defaultPattern.exec(text)
  ) {
    const name = match[1];
    if (!name) {
      continue;
    }
    definitions.push({
      kind: "default instance",
      name,
      offset: match.index + match[0].indexOf(name),
    });
  }

  for (const definition of definitions) {
    const usagePattern = new RegExp(
      `\\b${escapeRegex(definition.name)}\\b`,
      "g",
    );
    let count = 0;
    for (
      let usage = usagePattern.exec(text);
      usage;
      usage = usagePattern.exec(text)
    ) {
      if (isCommentLineAtIndex(text, usage.index)) {
        continue;
      }
      count += 1;
    }
    if (count > 1) {
      continue;
    }
    findings.push(
      rangeFinding(
        lineStarts,
        definition.offset,
        definition.offset + definition.name.length,
        "allium.definition.unused",
        `${capitalize(definition.kind)} '${definition.name}' is declared but not referenced elsewhere.`,
        "warning",
      ),
    );
  }

  return findings;
}

function findUnusedFieldIssues(text: string, lineStarts: number[]): Finding[] {
  const findings: Finding[] = [];
  const fields = collectDeclaredEntityFields(text);
  if (fields.length === 0) {
    return findings;
  }
  for (const field of fields) {
    const usagePattern = new RegExp(`\\.${escapeRegex(field.name)}\\b`, "g");
    let count = 0;
    for (
      let usage = usagePattern.exec(text);
      usage;
      usage = usagePattern.exec(text)
    ) {
      if (isCommentLineAtIndex(text, usage.index)) {
        continue;
      }
      count += 1;
    }
    if (count > 0) {
      continue;
    }
    findings.push(
      rangeFinding(
        lineStarts,
        field.offset,
        field.offset + field.name.length,
        "allium.field.unused",
        `Field '${field.entity}.${field.name}' is declared but not referenced elsewhere.`,
        "info",
      ),
    );
  }
  return findings;
}

function findUnreachableRuleTriggerIssues(
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const surfaces = blocks.filter((block) => block.kind === "surface");
  const provided = new Set<string>();
  for (const surface of surfaces) {
    for (const trigger of parseProvidesTriggerCalls(surface.body)) {
      provided.add(trigger.name);
    }
  }

  const produced = new Set<string>();
  const rules = blocks.filter((block) => block.kind === "rule");
  const ensureCallPattern = /^\s*ensures\s*:\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(/gm;
  // A trigger emitted on an `if`/`else if`/`else` branch or inside a `for`
  // iteration of an ensures value is an emission too (issue #19): capture the
  // leading call after each branch header's colon. Scoped to ensures clause
  // extents so branch calls in other clauses don't register, mirroring the
  // Rust analyzer which walks ensures values only.
  const branchCallPattern =
    /^[^\S\n]*(?:if|else(?:[^\S\n]+if)?|for)\b[^\n]*:\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(/gm;
  for (const rule of rules) {
    for (
      let match = ensureCallPattern.exec(rule.body);
      match;
      match = ensureCallPattern.exec(rule.body)
    ) {
      produced.add(match[1]);
    }
    for (const region of ensuresClauseRegions(rule.body)) {
      for (
        let match = branchCallPattern.exec(region);
        match;
        match = branchCallPattern.exec(region)
      ) {
        produced.add(match[1]);
      }
    }
  }

  for (const rule of rules) {
    const whenLine = rule.body.match(/^\s*when\s*:\s*(.+)$/m);
    if (!whenLine) {
      continue;
    }
    const triggerLine = whenLine[1].trim();
    if (
      triggerLine.includes(":") ||
      /\b(becomes|<=|>=|<|>|if|exists)\b/.test(triggerLine)
    ) {
      continue;
    }

    const callPattern = /([A-Za-z_][A-Za-z0-9_]*)\s*\(/g;
    for (
      let call = callPattern.exec(triggerLine);
      call;
      call = callPattern.exec(triggerLine)
    ) {
      const callName = call[1];
      // `alias/Trigger(...)` subscribes to a trigger emitted by an imported
      // spec. Single-file analysis cannot see the emitting module, so
      // qualified references are never flagged (issue #19).
      if (call.index > 0 && triggerLine[call.index - 1] === "/") {
        continue;
      }
      if (provided.has(callName) || produced.has(callName)) {
        continue;
      }
      const callOffset =
        rule.bodyStartOffset +
        rule.body.indexOf(whenLine[0]) +
        whenLine[0].indexOf(callName);
      findings.push(
        rangeFinding(
          lineStarts,
          callOffset,
          callOffset + callName.length,
          "allium.rule.unreachableTrigger",
          `Rule '${rule.name}' listens for trigger '${callName}' but no local surface provides or rule emits it.`,
          "info",
        ),
      );
    }
  }

  return findings;
}

/**
 * Extract the text of each `ensures:` clause value in a rule body: the tail
 * of the `ensures:` line plus every following line indented deeper than the
 * `ensures` keyword. Used to scope branch-emission scanning to ensures
 * clauses only, mirroring the Rust analyzer which walks ensures values.
 */
function ensuresClauseRegions(body: string): string[] {
  const regions: string[] = [];
  const lines = body.split("\n");
  for (let i = 0; i < lines.length; i++) {
    const match = lines[i].match(/^([^\S\n]*)ensures[^\S\n]*:(.*)$/);
    if (!match) {
      continue;
    }
    const indent = match[1].length;
    const parts = [match[2]];
    for (let j = i + 1; j < lines.length; j++) {
      const line = lines[j];
      if (line.trim().length > 0) {
        const lineIndent = line.length - line.trimStart().length;
        if (lineIndent <= indent) {
          break;
        }
      }
      parts.push(line);
    }
    regions.push(parts.join("\n"));
  }
  return regions;
}

function findExternalEntitySourceHints(
  text: string,
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const hasImports = blocks.some((block) => block.kind === "use");
  if (hasImports) {
    return findings;
  }
  const ruleBlocks = blocks.filter((block) => block.kind === "rule");
  const pattern = /^\s*external\s+entity\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/gm;
  for (let match = pattern.exec(text); match; match = pattern.exec(text)) {
    const name = match[1];
    const offset = match.index + match[0].indexOf(name);
    const namePattern = new RegExp(`\\b${escapeRegex(name)}\\b`);
    const referencedInRules = ruleBlocks.some((rule) =>
      namePattern.test(rule.body),
    );
    findings.push(
      rangeFinding(
        lineStarts,
        offset,
        offset + name.length,
        "allium.externalEntity.missingSourceHint",
        `External entity '${name}' has no obvious governing specification import in this module.`,
        referencedInRules ? "info" : "warning",
      ),
    );
  }
  return findings;
}

function findDeferredLocationHints(
  text: string,
  maskedText: string,
  lineStarts: number[],
): Finding[] {
  const findings: Finding[] = [];
  // Detect the `deferred` keyword on the masked text so a `deferred`-shaped
  // token inside a comment or string (which the Rust front end reads as
  // content, not a declaration) does not produce a spurious warning (#28). The
  // hint itself is then read from the *raw* text, since the `-- see:` / quoted
  // path convention lives in comment/string content the mask blanks out.
  const pattern = /^[^\S\n]*deferred\s+([A-Za-z_][A-Za-z0-9_.]*)/gm;
  for (
    let match = pattern.exec(maskedText);
    match;
    match = pattern.exec(maskedText)
  ) {
    const name = match[1];
    const offset = match.index + match[0].indexOf(name);
    const suffixStart = offset + name.length;
    const lineEnd = text.indexOf("\n", suffixStart);
    const suffix = text
      .slice(suffixStart, lineEnd < 0 ? text.length : lineEnd)
      .trim();
    // A location hint points at where the detail lives: a quoted path, a URL, or
    // the `-- see:` comment convention shown in the language reference.
    if (
      suffix.includes("http://") ||
      suffix.includes("https://") ||
      suffix.includes('"') ||
      suffix.includes("-- see:")
    ) {
      continue;
    }
    findings.push(
      rangeFinding(
        lineStarts,
        offset,
        offset + name.length,
        "allium.deferred.missingLocationHint",
        `Deferred specification '${name}' should include a location hint.`,
        "warning",
      ),
    );
  }
  return findings;
}

function findImplicitLambdaIssues(
  text: string,
  lineStarts: number[],
): Finding[] {
  const findings: Finding[] = [];
  const pattern = /\.((?:any|all|each))\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)/g;

  for (let match = pattern.exec(text); match; match = pattern.exec(text)) {
    if (isCommentLineAtIndex(text, match.index)) {
      continue;
    }
    const operator = match[1];
    const shorthand = match[2];
    const shorthandOffset = match.index + match[0].lastIndexOf(shorthand);
    findings.push(
      rangeFinding(
        lineStarts,
        shorthandOffset,
        shorthandOffset + shorthand.length,
        "allium.expression.implicitLambda",
        `Collection operator '${operator}' must use an explicit lambda (for example 'x => ...') instead of shorthand '${shorthand}'.`,
        "error",
      ),
    );
  }

  return findings;
}

function findNeverFireRuleIssues(
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
  rawText: string,
): Finding[] {
  const findings: Finding[] = [];
  const rules = blocks.filter((block) => block.kind === "rule");
  for (const rule of rules) {
    const requires = collectRuleClauseLines(rule.body).filter(
      (line) => line.clause === "requires",
    );
    const equalsByExpr = new Map<string, Set<string>>();
    const notEqualsByExpr = new Map<string, Set<string>>();

    for (const line of requires) {
      const match = line.text.match(
        /([A-Za-z_][A-Za-z0-9_.]*)\s*(=|!=)\s*("[^"]*"|[a-z_][a-z0-9_]*|-?\d+(?:\.\d+)?)/,
      );
      if (!match) {
        continue;
      }
      const expr = match[1];
      const operator = match[2];
      // The value group is anchored at the end of the match, so its offset in
      // the (masked) body is the match end minus its length; the mask is
      // length-preserving, so the same offsets index the raw source.
      const valueStart =
        rule.bodyStartOffset +
        line.startOffset +
        (match.index ?? 0) +
        match[0].length -
        match[3].length;
      const value = rawStringOperand(rawText, valueStart, match[3]);
      if (operator === "=") {
        const set = equalsByExpr.get(expr) ?? new Set<string>();
        set.add(value);
        equalsByExpr.set(expr, set);
      } else {
        const set = notEqualsByExpr.get(expr) ?? new Set<string>();
        set.add(value);
        notEqualsByExpr.set(expr, set);
      }
    }

    let contradictory = false;
    for (const [expr, equals] of equalsByExpr.entries()) {
      if (equals.size > 1) {
        contradictory = true;
      }
      const notEquals = notEqualsByExpr.get(expr);
      if (notEquals && [...equals].some((value) => notEquals.has(value))) {
        contradictory = true;
      }
    }

    if (!contradictory) {
      continue;
    }
    findings.push(
      rangeFinding(
        lineStarts,
        rule.nameStartOffset,
        rule.nameStartOffset + rule.name.length,
        "allium.rule.neverFires",
        `Rule '${rule.name}' has contradictory requires constraints and may never fire.`,
        "warning",
      ),
    );
  }
  return findings;
}

function findInvalidTriggerIssues(
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const rules = blocks.filter((block) => block.kind === "rule");
  for (const rule of rules) {
    const whenMatch = rule.body.match(/^\s*when\s*:\s*(.+)$/m);
    if (!whenMatch) {
      continue;
    }
    const trigger = whenMatch[1].trim();
    if (isValidTriggerShape(trigger)) {
      // The call form is structurally valid, but external-stimulus and chained
      // trigger parameters must be bare names — a `name: value` param (e.g. a
      // type annotation `account: Account`) is invalid. Report it at the param,
      // not as a misplaced undefinedBinding on the body (allium-tools#42).
      const named = firstNamedTriggerParam(trigger);
      if (named) {
        const lineOffset = rule.bodyStartOffset + rule.body.indexOf(whenMatch[0]);
        const paramOffset = lineOffset + whenMatch[0].indexOf(trigger) + named.index;
        findings.push(
          rangeFinding(
            lineStarts,
            paramOffset,
            paramOffset + named.name.length,
            "allium.rule.invalidTrigger",
            `Rule '${rule.name}' trigger parameter '${named.name}' uses a 'name: value' form. External-stimulus and chained trigger parameters are bare names (optionally suffixed with '?', or '_' to discard); the 'name: value' form is only valid in trigger emissions. Write '${named.name}' without the annotation.`,
            "error",
          ),
        );
      }
      continue;
    }
    const lineOffset = rule.bodyStartOffset + rule.body.indexOf(whenMatch[0]);
    findings.push(
      rangeFinding(
        lineStarts,
        lineOffset,
        lineOffset + whenMatch[0].length,
        "allium.rule.invalidTrigger",
        `Rule '${rule.name}' uses an unsupported trigger form in 'when:'.`,
        "error",
      ),
    );
  }
  return findings;
}

/**
 * Finds the first named/typed parameter in an external-stimulus or chained
 * trigger call (e.g. `AccountSeen(account: Account)`). The `Name(...)` matcher
 * also walks each call of an `or`-combined trigger. Returns the param name and
 * its index within `trigger`, or null when every param is a bare name.
 */
function firstNamedTriggerParam(
  trigger: string,
): { name: string; index: number } | null {
  const callPattern =
    /[A-Za-z_][A-Za-z0-9_]*(?:\/[A-Za-z_][A-Za-z0-9_]*)?\s*\(([^)]*)\)/g;
  for (
    let call = callPattern.exec(trigger);
    call;
    call = callPattern.exec(trigger)
  ) {
    const argsStr = call[1];
    const argsStart = call.index + call[0].indexOf(argsStr, call[0].indexOf("("));
    const namedArg = /(?:^|,)\s*([A-Za-z_][A-Za-z0-9_]*)\s*:/.exec(argsStr);
    if (namedArg) {
      return {
        name: namedArg[1],
        index: argsStart + namedArg.index + namedArg[0].indexOf(namedArg[1]),
      };
    }
  }
  return null;
}

/** Every unqualified PascalCase name in a type expression, with its node. */
function typeNamesIn(node: unknown, out: AstNode[]): void {
  const variant = nodeVariant(node);
  const body = (node as AstNode)?.[variant ?? ""] as AstNode | undefined;
  if (variant === "Ident" && /^[A-Z]/.test(String(body?.name ?? ""))) {
    out.push(body as AstNode);
  } else if (variant === "GenericType") {
    typeNamesIn(body?.name, out);
    for (const arg of (body?.args as unknown[]) ?? []) {
      typeNamesIn(arg, out);
    }
  } else if (variant === "TypeOptional") {
    typeNamesIn(body?.inner, out);
  }
}

/**
 * Types named by contract signatures must be declared locally or imported
 * (validation rule 42, #106). Mirrors the Rust `check_type_references`.
 * Qualified types are left to the cross-module pass.
 */
function findContractSignatureTypeIssues(
  text: string,
  lineStarts: number[],
): Finding[] {
  const findings: Finding[] = [];
  let declarations: unknown;
  try {
    declarations = (parseAllium(text).module as unknown as AstNode).declarations;
  } catch {
    return findings;
  }
  if (!Array.isArray(declarations)) {
    return findings;
  }
  const known = new Set<string>([
    ...collectDeclaredTypeNames(text),
    "String",
    "Integer",
    "Decimal",
    "Boolean",
    "Timestamp",
    "Duration",
    "List",
    "Set",
    "Map",
    "Any",
    "Void",
  ]);
  for (const decl of declarations) {
    const block = (decl as AstNode)?.Block as AstNode | undefined;
    if (block?.kind !== "Contract") {
      continue;
    }
    for (const item of (block.items as unknown[]) ?? []) {
      const signature = ((item as AstNode)?.kind as AstNode | undefined)
        ?.Signature as AstNode | undefined;
      if (!signature) {
        continue;
      }
      const names: AstNode[] = [];
      for (const param of (signature.params as AstNode[]) ?? []) {
        typeNamesIn(param.type_expr, names);
      }
      typeNamesIn(signature.return_type, names);
      for (const id of names) {
        if (known.has(id.name as string)) {
          continue;
        }
        const span = id.span as { start: number; end: number };
        findings.push(
          rangeFinding(
            lineStarts,
            span.start,
            span.end,
            "allium.type.undefinedReference",
            `Type reference '${id.name}' is not declared locally or imported.`,
            "error",
          ),
        );
      }
    }
  }
  return findings;
}

function isValidTriggerShape(trigger: string): boolean {
  const callPattern =
    /^[A-Za-z_][A-Za-z0-9_]*(?:\/[A-Za-z_][A-Za-z0-9_]*)?\s*\([^)]*\)\s*$/;
  if (callPattern.test(trigger)) {
    return true;
  }
  if (/\b(and|or)\b/.test(trigger)) {
    const parts = trigger
      .split(/\b(?:and|or)\b/)
      .map((part) => part.trim())
      .filter((part) => part.length > 0);
    if (parts.length > 1 && parts.every((part) => callPattern.test(part))) {
      return true;
    }
  }

  const typedPattern =
    /^([a-z_][a-z0-9_]*)\s*:\s*([A-Za-z_][A-Za-z0-9_]*(?:\/[A-Za-z_][A-Za-z0-9_]*)?)\.(.+)$/;
  const typedMatch = trigger.match(typedPattern);
  if (!typedMatch) {
    return false;
  }
  const tail = typedMatch[3].trim();
  if (/^created\b/.test(tail)) {
    return true;
  }
  if (/\bbecomes\b/.test(tail)) {
    return true;
  }
  if (/\btransitions_to\b/.test(tail)) {
    return true;
  }
  if (/(<=|>=|<|>)\s*now\b/.test(tail) || /\bnow\s*[-+]\s*\d/.test(tail)) {
    return true;
  }
  if (/^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*$/.test(tail)) {
    return true;
  }
  return false;
}

function findDuplicateRuleBehaviourIssues(
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const rules = blocks.filter((block) => block.kind === "rule");
  const signatureMap = new Map<string, typeof rules>();

  for (const rule of rules) {
    const signature = canonicalRuleSignature(rule.body);
    const existing = signatureMap.get(signature) ?? [];
    existing.push(rule);
    signatureMap.set(signature, existing);
  }

  for (const group of signatureMap.values()) {
    if (group.length < 2) {
      continue;
    }
    for (let i = 1; i < group.length; i += 1) {
      const duplicate = group[i];
      findings.push(
        rangeFinding(
          lineStarts,
          duplicate.startOffset,
          duplicate.startOffset + duplicate.name.length,
          "allium.rule.duplicateBehavior",
          `Rule '${duplicate.name}' duplicates behavior already expressed by '${group[0].name}'.`,
          "warning",
        ),
      );
    }
  }

  for (let i = 0; i < rules.length; i += 1) {
    for (let j = i + 1; j < rules.length; j += 1) {
      const shadowed = detectShadowedPair(rules[i], rules[j]);
      if (!shadowed) {
        continue;
      }
      findings.push(
        rangeFinding(
          lineStarts,
          shadowed.shadowed.startOffset,
          shadowed.shadowed.startOffset + shadowed.shadowed.name.length,
          "allium.rule.potentialShadow",
          `Rule '${shadowed.shadowed.name}' may be shadowed by broader rule '${shadowed.broader.name}'.`,
          "info",
        ),
      );
    }
  }

  return findings;
}

function canonicalRuleSignature(ruleBody: string): string {
  const when = (ruleBody.match(/^\s*when\s*:\s*(.+)$/m)?.[1] ?? "").trim();
  const requires = collectRuleClauseLines(ruleBody)
    .filter((line) => line.clause === "requires")
    .map((line) => normalizeClauseText(line.text))
    .sort();
  const ensures = collectRuleClauseLines(ruleBody)
    .filter((line) => line.clause === "ensures")
    .map((line) => normalizeClauseText(line.text))
    .sort();

  return `when:${normalizeClauseText(when)}|requires:${requires.join(",")}|ensures:${ensures.join(",")}`;
}

function detectShadowedPair(
  left: ReturnType<typeof parseAlliumBlocks>[number],
  right: ReturnType<typeof parseAlliumBlocks>[number],
): {
  broader: ReturnType<typeof parseAlliumBlocks>[number];
  shadowed: ReturnType<typeof parseAlliumBlocks>[number];
} | null {
  const leftWhen = (left.body.match(/^\s*when\s*:\s*(.+)$/m)?.[1] ?? "").trim();
  const rightWhen = (
    right.body.match(/^\s*when\s*:\s*(.+)$/m)?.[1] ?? ""
  ).trim();
  if (normalizeClauseText(leftWhen) !== normalizeClauseText(rightWhen)) {
    return null;
  }

  const leftEnsures = new Set(
    collectRuleClauseLines(left.body)
      .filter((line) => line.clause === "ensures")
      .map((line) => normalizeClauseText(line.text)),
  );
  const rightEnsures = new Set(
    collectRuleClauseLines(right.body)
      .filter((line) => line.clause === "ensures")
      .map((line) => normalizeClauseText(line.text)),
  );
  if (
    leftEnsures.size !== rightEnsures.size ||
    [...leftEnsures].some((item) => !rightEnsures.has(item))
  ) {
    return null;
  }

  const leftRequires = new Set(
    collectRuleClauseLines(left.body)
      .filter((line) => line.clause === "requires")
      .map((line) => normalizeClauseText(line.text)),
  );
  const rightRequires = new Set(
    collectRuleClauseLines(right.body)
      .filter((line) => line.clause === "requires")
      .map((line) => normalizeClauseText(line.text)),
  );

  if (
    isSubset(leftRequires, rightRequires) &&
    leftRequires.size < rightRequires.size
  ) {
    return { broader: left, shadowed: right };
  }
  if (
    isSubset(rightRequires, leftRequires) &&
    rightRequires.size < leftRequires.size
  ) {
    return { broader: right, shadowed: left };
  }
  return null;
}

function isSubset(values: Set<string>, maybeSuperset: Set<string>): boolean {
  for (const value of values) {
    if (!maybeSuperset.has(value)) {
      return false;
    }
  }
  return true;
}

function normalizeClauseText(value: string): string {
  return value.trim().replace(/\s+/g, " ");
}

function findExpressionTypeMismatchIssues(
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const rules = blocks.filter((block) => block.kind === "rule");
  for (const rule of rules) {
    const clauseLines = collectRuleClauseLines(rule.body);
    for (const line of clauseLines) {
      if (line.clause !== "requires" && line.clause !== "ensures") {
        continue;
      }
      if (isCommentLineAtIndex(rule.body, line.startOffset)) {
        continue;
      }

      const comparison = line.text.match(
        /("[^"]*"|[A-Za-z_][A-Za-z0-9_.]*)\s*(<=|>=|<|>)\s*("[^"]*"|[A-Za-z_][A-Za-z0-9_.]*|-?\d+(?:\.\d+)?)/,
      );
      if (comparison) {
        const lhs = comparison[1];
        const rhs = comparison[3];
        if (lhs.startsWith('"') || rhs.startsWith('"')) {
          const mismatchOffset =
            rule.bodyStartOffset +
            line.startOffset +
            line.text.indexOf(comparison[0]);
          findings.push(
            rangeFinding(
              lineStarts,
              mismatchOffset,
              mismatchOffset + comparison[0].length,
              "allium.expression.typeMismatch",
              `Comparison '${comparison[0]}' mixes string and ordered comparison operators.`,
              "error",
            ),
          );
          continue;
        }
      }

      const arithmetic = line.text.match(
        /("[^"]*"|-?\d+(?:\.\d+)?|[A-Za-z_][A-Za-z0-9_.]*)\s*([+\-*/])\s*("[^"]*"|-?\d+(?:\.\d+)?|[A-Za-z_][A-Za-z0-9_.]*)/,
      );
      if (arithmetic) {
        const lhs = arithmetic[1];
        const rhs = arithmetic[3];
        if (lhs.startsWith('"') || rhs.startsWith('"')) {
          const mismatchOffset =
            rule.bodyStartOffset +
            line.startOffset +
            line.text.indexOf(arithmetic[0]);
          findings.push(
            rangeFinding(
              lineStarts,
              mismatchOffset,
              mismatchOffset + arithmetic[0].length,
              "allium.expression.typeMismatch",
              `Arithmetic expression '${arithmetic[0]}' mixes string and numeric terms.`,
              "error",
            ),
          );
        }
      }

      const equality = line.text.match(
        /("[^"]*"|-?\d+(?:\.\d+)?)\s*(=|!=)\s*("[^"]*"|-?\d+(?:\.\d+)?)/,
      );
      if (equality) {
        const lhs = equality[1];
        const rhs = equality[3];
        const lhsString = lhs.startsWith('"');
        const rhsString = rhs.startsWith('"');
        if (lhsString !== rhsString) {
          const mismatchOffset =
            rule.bodyStartOffset +
            line.startOffset +
            line.text.indexOf(equality[0]);
          findings.push(
            rangeFinding(
              lineStarts,
              mismatchOffset,
              mismatchOffset + equality[0].length,
              "allium.expression.typeMismatch",
              `Equality expression '${equality[0]}' compares incompatible literal types.`,
              "error",
            ),
          );
        }
      }
    }
  }
  return findings;
}

function capitalize(value: string): string {
  return value[0].toUpperCase() + value.slice(1);
}

function findDerivedCircularDependencyIssues(
  text: string,
  lineStarts: number[],
): Finding[] {
  const findings: Finding[] = [];
  const entities = parseEntityDerivedDefinitions(text);
  for (const entity of entities) {
    const byName = new Map(entity.derived.map((item) => [item.name, item]));
    const graph = new Map<string, Set<string>>();
    for (const item of entity.derived) {
      const deps = new Set<string>();
      const tokenPattern = /\b([A-Za-z_][A-Za-z0-9_]*)\b/g;
      for (
        let token = tokenPattern.exec(item.expression);
        token;
        token = tokenPattern.exec(item.expression)
      ) {
        const name = token[1];
        if (name === item.name || !byName.has(name)) {
          continue;
        }
        deps.add(name);
      }
      graph.set(item.name, deps);
    }

    const visiting = new Set<string>();
    const visited = new Set<string>();
    const cycleMembers = new Set<string>();

    const dfs = (node: string): void => {
      if (visited.has(node) || cycleMembers.has(node)) {
        return;
      }
      if (visiting.has(node)) {
        cycleMembers.add(node);
        return;
      }
      visiting.add(node);
      const deps = graph.get(node) ?? new Set<string>();
      for (const dep of deps) {
        if (visiting.has(dep)) {
          cycleMembers.add(node);
          cycleMembers.add(dep);
          continue;
        }
        dfs(dep);
        if (cycleMembers.has(dep)) {
          cycleMembers.add(node);
        }
      }
      visiting.delete(node);
      visited.add(node);
    };

    for (const name of graph.keys()) {
      dfs(name);
    }

    for (const name of cycleMembers) {
      const item = byName.get(name);
      if (!item) {
        continue;
      }
      findings.push(
        rangeFinding(
          lineStarts,
          item.startOffset,
          item.startOffset + item.name.length,
          "allium.derived.circularDependency",
          `Derived value '${entity.name}.${name}' participates in a circular dependency.`,
          "error",
        ),
      );
    }
  }
  return findings;
}

function findDuplicateNamedSurfaceBlocks(
  surface: ReturnType<typeof parseAlliumBlocks>[number],
  lineStarts: number[],
  keyword: "requires" | "provides",
  code: string,
): Finding[] {
  const findings: Finding[] = [];
  const seen = new Set<string>();
  const pattern = new RegExp(
    `^\\s*${keyword}\\s+([A-Za-z_][A-Za-z0-9_]*)\\s*:`,
    "gm",
  );
  for (
    let match = pattern.exec(surface.body);
    match;
    match = pattern.exec(surface.body)
  ) {
    const name = match[1];
    if (!seen.has(name)) {
      seen.add(name);
      continue;
    }
    const offset =
      surface.bodyStartOffset + match.index + match[0].indexOf(name);
    findings.push(
      rangeFinding(
        lineStarts,
        offset,
        offset + name.length,
        code,
        `Surface '${surface.name}' has duplicate named '${keyword}' block '${name}'.`,
        "error",
      ),
    );
  }
  return findings;
}

function parseRelatedReferences(
  body: string,
): Array<{ name: string; offsetInBody: number }> {
  const refs: Array<{ name: string; offsetInBody: number }> = [];
  const relatedPattern = /^(\s*)related\s*:\s*$/gm;
  for (
    let related = relatedPattern.exec(body);
    related;
    related = relatedPattern.exec(body)
  ) {
    const baseIndent = (related[1] ?? "").length;
    const sectionStart = related.index + related[0].length + 1;
    let cursor = sectionStart;

    while (cursor < body.length) {
      const nextNewline = body.indexOf("\n", cursor);
      const lineEnd = nextNewline >= 0 ? nextNewline : body.length;
      const line = body.slice(cursor, lineEnd);
      const trimmed = line.trim();
      const indent = (line.match(/^\s*/) ?? [""])[0].length;

      if (trimmed.length === 0) {
        cursor = lineEnd + 1;
        continue;
      }
      if (indent <= baseIndent) {
        break;
      }
      if (!trimmed.startsWith("--")) {
        const clauseMatch = trimmed.match(
          /^([A-Za-z_][A-Za-z0-9_]*)(?:\s*\(.*\))?(?:\s+when\s+.*)?$/,
        );
        if (clauseMatch) {
          const nameStart = line.indexOf(clauseMatch[1]);
          refs.push({
            name: clauseMatch[1],
            offsetInBody: cursor + nameStart,
          });
        }
      }

      cursor = lineEnd + 1;
    }
  }
  return refs;
}

function parseVariantDeclarations(
  text: string,
): Array<{ name: string; base: string; startOffset: number }> {
  const out: Array<{ name: string; base: string; startOffset: number }> = [];
  const pattern =
    /^\s*variant\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([A-Za-z_][A-Za-z0-9_]*)\s*\{/gm;
  for (let match = pattern.exec(text); match; match = pattern.exec(text)) {
    out.push({
      name: match[1],
      base: match[2],
      startOffset: match.index + match[0].indexOf(match[1]),
    });
  }
  return out;
}

function collectTypeSchemas(
  text: string,
): Map<string, Map<string, { typeName: string; isCollection: boolean }>> {
  const schemas = new Map<
    string,
    Map<string, { typeName: string; isCollection: boolean }>
  >();
  const blockPattern =
    /^\s*(?:external\s+entity|entity|value|variant)\s+([A-Za-z_][A-Za-z0-9_]*)(?:\s*:\s*[A-Za-z_][A-Za-z0-9_]*)?\s*\{/gm;
  for (
    let block = blockPattern.exec(text);
    block;
    block = blockPattern.exec(text)
  ) {
    const typeName = block[1];
    const open = text.indexOf("{", block.index);
    if (open < 0) {
      continue;
    }
    const close = findMatchingBrace(text, open);
    if (close < 0) {
      continue;
    }
    const body = text.slice(open + 1, close);
    const fields = new Map<
      string,
      { typeName: string; isCollection: boolean }
    >();
    const fieldPattern = /^\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.+)\s*$/gm;
    for (
      let field = fieldPattern.exec(body);
      field;
      field = fieldPattern.exec(body)
    ) {
      const name = field[1];
      const rhs = field[2].replace(/\s*--.*$/, "").trim();
      if (
        /^[A-Za-z_][A-Za-z0-9_]*\s+for\s+this\s+[A-Za-z_][A-Za-z0-9_]*$/.test(
          rhs,
        )
      ) {
        const relType = rhs.split(/\s+/)[0];
        fields.set(name, { typeName: relType, isCollection: true });
        continue;
      }
      const withMatch = rhs.match(
        /^(Set<\s*)?([A-Za-z_][A-Za-z0-9_]*(?:\/[A-Za-z_][A-Za-z0-9_]*)?)(\s*>)?(\?)?\s+with\s/,
      );
      if (withMatch) {
        // A relationship holds any number only as `Set<T>`, or as a
        // deprecated bare `T` with a plural name (ALP-30).
        const [, set, target, close, optional] = withMatch;
        const many = set
          ? !!close && !optional
          : !optional &&
            implicitCardinality(name, target.split("/").pop()!) === "many";
        fields.set(name, { typeName: target, isCollection: many });
        continue;
      }
      if (rhs.includes(" with ")) {
        continue;
      }
      const cleaned = rhs.replace(/\?$/, "");
      const genericMatch = cleaned.match(
        /^(List|Set|Map)<\s*([A-Za-z_][A-Za-z0-9_]*)/,
      );
      if (genericMatch) {
        fields.set(name, { typeName: genericMatch[2], isCollection: true });
        continue;
      }
      if (/^[a-z_][a-z0-9_]*(?:\s*\|\s*[a-z_][a-z0-9_]*)+$/.test(cleaned)) {
        fields.set(name, { typeName: "__enum", isCollection: false });
        continue;
      }
      const direct = cleaned.match(/^([A-Za-z_][A-Za-z0-9_]*)$/);
      if (direct) {
        fields.set(name, { typeName: direct[1], isCollection: false });
      }
    }
    schemas.set(typeName, fields);
  }
  return schemas;
}

function collectRulePathSuffixes(
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Set<string> {
  const suffixes = new Set<string>();
  const rules = blocks.filter((block) => block.kind === "rule");
  const pattern = /\b([a-z_][a-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+)\b/g;
  for (const rule of rules) {
    for (
      let match = pattern.exec(rule.body);
      match;
      match = pattern.exec(rule.body)
    ) {
      if (isCommentLineAtIndex(rule.body, match.index)) {
        continue;
      }
      const parts = match[1].split(".");
      if (parts.length < 2) {
        continue;
      }
      suffixes.add(parts.slice(1).join("."));
    }
  }
  return suffixes;
}

function collectSurfaceBindingTypes(body: string): Map<string, string> {
  const bindings = new Map<string, string>();
  const patterns = [
    /^\s*(?:facing|for)\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([A-Za-z_][A-Za-z0-9_]*)/m,
    /^\s*context\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([A-Za-z_][A-Za-z0-9_]*)/m,
  ];
  for (const pattern of patterns) {
    const match = body.match(pattern);
    if (match) {
      bindings.set(match[1], match[2]);
    }
  }
  return bindings;
}

function isReachablePath(
  parts: string[],
  rootType: string,
  schemas: Map<
    string,
    Map<string, { typeName: string; isCollection: boolean }>
  >,
): boolean {
  let currentType = rootType;
  for (let i = 1; i < parts.length; i += 1) {
    const fields = schemas.get(currentType);
    if (!fields) {
      return true;
    }
    const field = fields.get(parts[i]);
    if (!field) {
      return false;
    }
    currentType = field.typeName;
  }
  return true;
}

function resolvePathType(
  parts: string[],
  bindings: Map<string, string>,
  schemas: Map<
    string,
    Map<string, { typeName: string; isCollection: boolean }>
  >,
): { typeName: string; baseType: string; isCollection: boolean } | null {
  const root = parts[0];
  const rootType = bindings.get(root);
  if (!rootType) {
    return null;
  }
  let currentType = rootType;
  let current: { typeName: string; baseType: string; isCollection: boolean } = {
    typeName: rootType,
    baseType: rootType,
    isCollection: false,
  };
  for (let i = 1; i < parts.length; i += 1) {
    const fields = schemas.get(currentType);
    if (!fields) {
      return null;
    }
    const field = fields.get(parts[i]);
    if (!field) {
      return null;
    }
    current = {
      typeName: field.typeName,
      baseType: field.typeName,
      isCollection: field.isCollection,
    };
    currentType = field.typeName;
  }
  return current;
}

function parseVariantFieldDefinitions(text: string): Array<{
  name: string;
  base: string;
  fields: string[];
}> {
  const out: Array<{ name: string; base: string; fields: string[] }> = [];
  const pattern =
    /^\s*variant\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([A-Za-z_][A-Za-z0-9_]*)\s*\{/gm;
  for (let match = pattern.exec(text); match; match = pattern.exec(text)) {
    const open = text.indexOf("{", match.index);
    if (open < 0) {
      continue;
    }
    const close = findMatchingBrace(text, open);
    if (close < 0) {
      continue;
    }
    const body = text.slice(open + 1, close);
    const fields: string[] = [];
    const fieldPattern = /^\s*([A-Za-z_][A-Za-z0-9_]*)\s*:/gm;
    for (
      let field = fieldPattern.exec(body);
      field;
      field = fieldPattern.exec(body)
    ) {
      fields.push(field[1]);
    }
    out.push({ name: match[1], base: match[2], fields });
  }
  return out;
}

function collectDiscriminatorFieldsByEntity(text: string): Map<string, string> {
  const out = new Map<string, string>();
  const entities = parseEntityBlocks(text);
  for (const entity of entities) {
    for (const field of entity.pipeFields) {
      if (!field.hasCapitalizedName || !field.allNamesCapitalized) {
        continue;
      }
      out.set(entity.name, field.fieldName);
    }
  }
  return out;
}

function parseEntityDerivedDefinitions(text: string): Array<{
  name: string;
  derived: Array<{ name: string; expression: string; startOffset: number }>;
}> {
  const entities: Array<{
    name: string;
    derived: Array<{ name: string; expression: string; startOffset: number }>;
  }> = [];
  const pattern =
    /^\s*(?:external\s+)?entity\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/gm;
  for (let match = pattern.exec(text); match; match = pattern.exec(text)) {
    const open = text.indexOf("{", match.index);
    if (open < 0) {
      continue;
    }
    const close = findMatchingBrace(text, open);
    if (close < 0) {
      continue;
    }
    const body = text.slice(open + 1, close);
    const derived: Array<{
      name: string;
      expression: string;
      startOffset: number;
    }> = [];
    let cursor = 0;
    while (cursor < body.length) {
      const lineEnd = body.indexOf("\n", cursor);
      const end = lineEnd >= 0 ? lineEnd : body.length;
      const line = body.slice(cursor, end);
      const fieldMatch = line.match(
        /^\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.+)\s*$/,
      );
      if (fieldMatch) {
        const fieldName = fieldMatch[1];
        const rhs = fieldMatch[2].trim();
        if (looksLikeDerivedExpression(rhs)) {
          derived.push({
            name: fieldName,
            expression: rhs,
            startOffset: open + 1 + cursor + line.indexOf(fieldName),
          });
        }
      }
      cursor = end + 1;
    }
    entities.push({ name: match[1], derived });
  }
  return entities;
}

function looksLikeDerivedExpression(rhs: string): boolean {
  if (/^[A-Z][A-Za-z0-9_]*(?:\??|<[A-Za-z0-9_<>, ?/|]+>)?$/.test(rhs)) {
    return false;
  }
  if (/^[a-z_][a-z0-9_]*(?:\s*\|\s*[a-z_][a-z0-9_]*)+$/.test(rhs)) {
    return false;
  }
  if (
    /^[A-Za-z_][A-Za-z0-9_]*\s+for\s+this\s+[A-Za-z_][A-Za-z0-9_]*$/.test(rhs)
  ) {
    return false;
  }
  return /[.()><=+\-*/]|(\bwith\b)|(\bcount\b)|(\bany\b)|(\ball\b)|(\bnow\b)/.test(
    rhs,
  );
}

function collectDeclaredTypeNames(text: string): string[] {
  const out = new Set<string>();
  const patterns = [
    /^\s*(?:external\s+)?entity\s+([A-Za-z_][A-Za-z0-9_]*)\b/gm,
    /^\s*value\s+([A-Za-z_][A-Za-z0-9_]*)\b/gm,
    /^\s*variant\s+([A-Za-z_][A-Za-z0-9_]*)\b/gm,
    /^\s*enum\s+([A-Za-z_][A-Za-z0-9_]*)\b/gm,
    /^\s*actor\s+([A-Za-z_][A-Za-z0-9_]*)\b/gm,
  ];
  for (const pattern of patterns) {
    for (let match = pattern.exec(text); match; match = pattern.exec(text)) {
      out.add(match[1]);
    }
  }
  return [...out];
}

function collectFieldTypeSites(
  text: string,
): Array<{ typeExpression: string; startOffset: number }> {
  const out: Array<{ typeExpression: string; startOffset: number }> = [];
  const blockPattern =
    /^\s*(?:external\s+entity|entity|value|variant)\s+[A-Za-z_][A-Za-z0-9_]*(?:\s*:\s*[A-Za-z_][A-Za-z0-9_]*)?\s*\{/gm;
  for (
    let block = blockPattern.exec(text);
    block;
    block = blockPattern.exec(text)
  ) {
    const open = text.indexOf("{", block.index);
    if (open < 0) {
      continue;
    }
    const close = findMatchingBrace(text, open);
    if (close < 0) {
      continue;
    }
    const body = text.slice(open + 1, close);
    const fieldPattern = /^\s*[A-Za-z_][A-Za-z0-9_]*\s*:\s*([^=\n]+)$/gm;
    for (
      let field = fieldPattern.exec(body);
      field;
      field = fieldPattern.exec(body)
    ) {
      const typeExpression = field[1].replace(/\s--.*$/, "").trim();
      out.push({
        typeExpression,
        startOffset: open + 1 + field.index + field[0].indexOf(typeExpression),
      });
    }
  }
  return out;
}

function collectEntityStatusEnums(text: string): Map<string, Set<string>> {
  const out = new Map<string, Set<string>>();
  const entityPattern =
    /^\s*(?:external\s+)?entity\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/gm;
  for (
    let entity = entityPattern.exec(text);
    entity;
    entity = entityPattern.exec(text)
  ) {
    const open = text.indexOf("{", entity.index);
    if (open < 0) {
      continue;
    }
    const close = findMatchingBrace(text, open);
    if (close < 0) {
      continue;
    }
    const body = text.slice(open + 1, close);
    const statusField = body.match(
      /^\s*status\s*:\s*([a-z_][a-z0-9_]*(?:\s*\|\s*[a-z_][a-z0-9_]*)+)\s*$/m,
    );
    if (!statusField) {
      continue;
    }
    const values = statusField[1]
      .split("|")
      .map((v) => v.trim())
      .filter((v) => v.length > 0);
    out.set(entity[1], new Set(values));
  }
  return out;
}

function validateTypeNameReference(
  typeName: string,
  offset: number,
  lineStarts: number[],
  declaredTypes: Set<string>,
  aliases: Set<string>,
  undefinedTypeCode: string,
  undefinedAliasCode: string,
): Finding[] {
  if (typeName.includes("/")) {
    const alias = typeName.split("/")[0];
    if (aliases.has(alias)) {
      return [];
    }
    return [
      rangeFinding(
        lineStarts,
        offset,
        offset + typeName.length,
        undefinedAliasCode,
        `Type reference '${typeName}' uses unknown import alias '${alias}'.`,
        "error",
      ),
    ];
  }
  if (/^[a-z]/.test(typeName) || declaredTypes.has(typeName)) {
    return [];
  }
  return [
    rangeFinding(
      lineStarts,
      offset,
      offset + typeName.length,
      undefinedTypeCode,
      `Type reference '${typeName}' is not declared locally or imported.`,
      "error",
    ),
  ];
}

function parseEntityBlocks(text: string): Array<{
  name: string;
  pipeFields: Array<{
    fieldName: string;
    names: string[];
    rawNames: string;
    allNamesCapitalized: boolean;
    hasCapitalizedName: boolean;
    startOffset: number;
  }>;
}> {
  const entities: Array<{
    name: string;
    pipeFields: Array<{
      fieldName: string;
      names: string[];
      rawNames: string;
      allNamesCapitalized: boolean;
      hasCapitalizedName: boolean;
      startOffset: number;
    }>;
  }> = [];
  const pattern =
    /^\s*(?:external\s+)?entity\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/gm;
  for (let match = pattern.exec(text); match; match = pattern.exec(text)) {
    const open = text.indexOf("{", match.index);
    if (open < 0) {
      continue;
    }
    const close = findMatchingBrace(text, open);
    if (close < 0) {
      continue;
    }
    const body = text.slice(open + 1, close);
    const pipeFields: Array<{
      fieldName: string;
      names: string[];
      rawNames: string;
      allNamesCapitalized: boolean;
      hasCapitalizedName: boolean;
      startOffset: number;
    }> = [];
    const fieldPattern =
      /^\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([A-Za-z_][A-Za-z0-9_]*(?:\s*\|\s*[A-Za-z_][A-Za-z0-9_]*)+)\s*$/gm;
    for (
      let field = fieldPattern.exec(body);
      field;
      field = fieldPattern.exec(body)
    ) {
      const rawNames = field[2];
      const names = rawNames.split("|").map((v) => v.trim());
      const hasCapitalizedName = names.some((n) => /^[A-Z]/.test(n));
      const allNamesCapitalized = names.every((n) => /^[A-Z]/.test(n));
      pipeFields.push({
        fieldName: field[1],
        names,
        rawNames,
        hasCapitalizedName,
        allNamesCapitalized,
        startOffset: open + 1 + field.index + field[0].indexOf(rawNames),
      });
    }
    entities.push({ name: match[1], pipeFields });
  }
  return entities;
}

function collectDeclaredEntityFields(
  text: string,
): Array<{ entity: string; name: string; offset: number }> {
  const out: Array<{ entity: string; name: string; offset: number }> = [];
  const entityPattern =
    /^\s*(?:external\s+)?entity\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/gm;
  for (
    let entity = entityPattern.exec(text);
    entity;
    entity = entityPattern.exec(text)
  ) {
    const entityName = entity[1];
    const open = text.indexOf("{", entity.index);
    if (open < 0) {
      continue;
    }
    const close = findMatchingBrace(text, open);
    if (close < 0) {
      continue;
    }
    const body = text.slice(open + 1, close);
    // Collect transitions block ranges to exclude from field scanning.
    // `terminal:` inside transitions blocks is a keyword, not a field.
    const transitionsRanges: Array<[number, number]> = [];
    const transPattern = /\btransitions\s+\w+\s*\{/g;
    for (
      let tm = transPattern.exec(body);
      tm;
      tm = transPattern.exec(body)
    ) {
      const tOpen = body.indexOf("{", tm.index);
      if (tOpen < 0) continue;
      const tClose = findMatchingBrace(text, open + 1 + tOpen);
      if (tClose < 0) continue;
      transitionsRanges.push([tOpen, tClose - (open + 1)]);
    }
    const fieldPattern = /^\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.+)$/gm;
    for (
      let field = fieldPattern.exec(body);
      field;
      field = fieldPattern.exec(body)
    ) {
      const name = field[1];
      const rhs = field[2].trim();
      if (rhs.length === 0) {
        continue;
      }
      if (
        transitionsRanges.some(
          ([s, e]) => field!.index >= s && field!.index <= e,
        )
      ) {
        continue;
      }
      out.push({
        entity: entityName,
        name,
        offset: open + 1 + field.index + field[0].indexOf(name),
      });
    }
  }
  return out;
}

function applySuppressions(
  findings: Finding[],
  text: string,
  lineStarts: number[],
): Finding[] {
  const directives = collectSuppressions(text, lineStarts);
  return findings.filter((finding) => {
    const line = finding.start.line;
    const lineSuppressed = directives.get(line);
    const prevLineSuppressed = directives.get(line - 1);
    const active = lineSuppressed ?? prevLineSuppressed;
    if (!active) {
      return true;
    }
    return !(active.has("all") || active.has(finding.code));
  });
}

function collectSuppressions(
  text: string,
  lineStarts: number[],
): Map<number, Set<string>> {
  const suppressionByLine = new Map<number, Set<string>>();
  const pattern = /^[^\S\n]*--\s*allium-ignore\s+([A-Za-z0-9._,\- \t]+)$/gm;
  for (let match = pattern.exec(text); match; match = pattern.exec(text)) {
    const line = offsetToPosition(lineStarts, match.index).line;
    const codes = match[1]
      .split(",")
      .map((value) => value.trim())
      .filter(Boolean);
    suppressionByLine.set(line, new Set(codes));
  }
  return suppressionByLine;
}

function isCommentLineAtIndex(text: string, index: number): boolean {
  const lineStart = text.lastIndexOf("\n", index) + 1;
  const lineEnd = text.indexOf("\n", index);
  const line = text.slice(lineStart, lineEnd >= 0 ? lineEnd : text.length);
  return /^\s*--/.test(line);
}

function findInvariantVerificationIssues(
  text: string,
  lineStarts: number[],
  blocks: ReturnType<typeof parseAlliumBlocks>,
): Finding[] {
  const findings: Finding[] = [];
  const statusByEntity = collectEntityStatusEnums(text);
  if (statusByEntity.size === 0) {
    return findings;
  }

  const fieldTypes = collectFieldEntityTypes(text, statusByEntity);
  const contextTypes = collectContextBindingTypes(blocks);

  // Parse top-level invariant blocks
  interface InvariantPattern {
    name: string;
    prohibitedStatus: string;
    keyField: string;
  }

  const invariants: InvariantPattern[] = [];
  const invariantHeaderRe = /^\s*invariant\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/gm;
  for (
    let m = invariantHeaderRe.exec(text);
    m;
    m = invariantHeaderRe.exec(text)
  ) {
    const name = m[1];
    const openBrace = text.indexOf("{", m.index);
    if (openBrace < 0) continue;
    const closeBrace = findMatchingBrace(text, openBrace);
    if (closeBrace < 0) continue;
    const body = text.slice(openBrace + 1, closeBrace);

    // Extract prohibited status from "not (a.status = VALUE and b.status = VALUE)"
    const notMatch = body.match(
      /not\s*\(\s*[a-z_]+\.status\s*=\s*([a-z_][a-z0-9_]*)\s+and\s+[a-z_]+\.status\s*=\s*([a-z_][a-z0-9_]*)\s*\)/,
    );
    if (!notMatch || notMatch[1] !== notMatch[2]) continue;
    const prohibitedStatus = notMatch[1];

    // Extract key field from "a.field = b.field" where field names match
    const keyFieldMatch = body.match(
      /([a-z_]+)\.([a-z_][a-z0-9_]*)\s*=\s*([a-z_]+)\.([a-z_][a-z0-9_]*)/,
    );
    if (!keyFieldMatch || keyFieldMatch[2] !== keyFieldMatch[4]) continue;
    const keyField = keyFieldMatch[2];

    invariants.push({ name, prohibitedStatus, keyField });
  }

  if (invariants.length === 0) {
    return findings;
  }

  // Collect rule effects: status assignments and field modifications
  interface RuleEffect {
    name: string;
    nameStartOffset: number;
    nameLength: number;
    statusSets: Array<{ entity: string; target: string }>;
    fieldSets: Set<string>;
    requires: Array<{ entity: string; field: string; value: string }>;
  }

  const ruleEffects: RuleEffect[] = [];
  const ruleBlocks = blocks.filter((block) => block.kind === "rule");

  for (const rule of ruleBlocks) {
    const bindingTypes = collectRuleBindingTypes(rule.body, contextTypes);
    const clauseLines = collectRuleClauseLines(rule.body);
    const statusSets: Array<{ entity: string; target: string }> = [];
    const fieldSets = new Set<string>();
    const requires: Array<{ entity: string; field: string; value: string }> =
      [];

    for (const line of clauseLines) {
      if (line.clause === "ensures") {
        // Direct: binding.status = value
        const directMatch = line.text.match(
          /([a-z_][a-z0-9_]*)\.status\s*=\s*([a-z_][a-z0-9_]*)\b/,
        );
        if (directMatch) {
          const binding = directMatch[1];
          const target = directMatch[2];
          const entity = resolveBindingEntity(
            binding,
            target,
            bindingTypes,
            statusByEntity,
          );
          if (entity) {
            statusSets.push({ entity, target });
            fieldSets.add(`${entity}.status`);
          }
        }

        // Nested: binding.field.status = value
        const nestedMatch = line.text.match(
          /([a-z_][a-z0-9_]*)\.([a-z_][a-z0-9_]*)\.status\s*=\s*([a-z_][a-z0-9_]*)\b/,
        );
        if (nestedMatch) {
          const rootBinding = nestedMatch[1];
          const midField = nestedMatch[2];
          const target = nestedMatch[3];
          const rootEntity = resolveBindingEntity(
            rootBinding,
            undefined,
            bindingTypes,
            statusByEntity,
          );
          if (rootEntity) {
            const entityFields = fieldTypes.get(rootEntity);
            const nestedEntity = entityFields?.get(midField);
            if (nestedEntity) {
              statusSets.push({ entity: nestedEntity, target });
              fieldSets.add(`${nestedEntity}.status`);
            }
          }
        }

        // General field assignments: binding.field = value
        const fieldMatch = line.text.match(
          /([a-z_][a-z0-9_]*)\.([a-z_][a-z0-9_]*)\s*=\s*([a-z_][a-z0-9_]*)\b/,
        );
        if (fieldMatch) {
          const binding = fieldMatch[1];
          const field = fieldMatch[2];
          const entity = resolveBindingEntity(
            binding,
            undefined,
            bindingTypes,
            statusByEntity,
          );
          if (entity) {
            fieldSets.add(`${entity}.${field}`);
          }
        }

        // General nested field assignments: binding.field.subfield = value
        const nestedFieldMatch = line.text.match(
          /([a-z_][a-z0-9_]*)\.([a-z_][a-z0-9_]*)\.([a-z_][a-z0-9_]*)\s*=\s*([a-z_][a-z0-9_]*)\b/,
        );
        if (nestedFieldMatch) {
          const rootBinding = nestedFieldMatch[1];
          const midField = nestedFieldMatch[2];
          const subField = nestedFieldMatch[3];
          const rootEntity = resolveBindingEntity(
            rootBinding,
            undefined,
            bindingTypes,
            statusByEntity,
          );
          if (rootEntity) {
            const entityFields = fieldTypes.get(rootEntity);
            const nestedEntity = entityFields?.get(midField);
            if (nestedEntity) {
              fieldSets.add(`${nestedEntity}.${subField}`);
            }
          }
        }
      }

      if (line.clause === "requires") {
        // Direct: binding.field = value
        const reqMatch = line.text.match(
          /([a-z_][a-z0-9_]*)\.([a-z_][a-z0-9_]*)\s*=\s*([a-z_][a-z0-9_]*)\b/,
        );
        if (reqMatch) {
          const binding = reqMatch[1];
          const field = reqMatch[2];
          const value = reqMatch[3];
          const entity = resolveBindingEntity(
            binding,
            field === "status" ? value : undefined,
            bindingTypes,
            statusByEntity,
          );
          if (entity) {
            requires.push({ entity, field, value });
          }
        }

        // Nested: binding.field.status = value
        const nestedReqMatch = line.text.match(
          /([a-z_][a-z0-9_]*)\.([a-z_][a-z0-9_]*)\.status\s*=\s*([a-z_][a-z0-9_]*)\b/,
        );
        if (nestedReqMatch) {
          const rootBinding = nestedReqMatch[1];
          const midField = nestedReqMatch[2];
          const value = nestedReqMatch[3];
          const rootEntity = resolveBindingEntity(
            rootBinding,
            undefined,
            bindingTypes,
            statusByEntity,
          );
          if (rootEntity) {
            const entityFields = fieldTypes.get(rootEntity);
            const nestedEntity = entityFields?.get(midField);
            if (nestedEntity) {
              requires.push({ entity: nestedEntity, field: "status", value });
            }
          }
        }
      }
    }

    ruleEffects.push({
      name: rule.name,
      nameStartOffset: rule.nameStartOffset,
      nameLength: rule.name.length,
      statusSets,
      fieldSets,
      requires,
    });
  }

  // Check each invariant against rule effects
  for (const inv of invariants) {
    // Resolve the key field to an entity type
    let keyEntityType: string | undefined;
    for (const [, fields] of fieldTypes) {
      const resolved = fields.get(inv.keyField);
      if (resolved) {
        keyEntityType = resolved;
        break;
      }
    }

    for (const effect of ruleEffects) {
      for (const { entity, target } of effect.statusSets) {
        if (target !== inv.prohibitedStatus) continue;

        // Check if the rule has a guard that modifies the key entity type
        let hasGuard = false;
        if (keyEntityType) {
          const prefix = `${keyEntityType}.`;
          for (const f of effect.fieldSets) {
            if (f.startsWith(prefix)) {
              hasGuard = true;
              break;
            }
          }
          if (!hasGuard) {
            for (const req of effect.requires) {
              if (req.entity === keyEntityType) {
                hasGuard = true;
                break;
              }
            }
          }
        }

        if (!hasGuard) {
          findings.push(
            rangeFinding(
              lineStarts,
              effect.nameStartOffset,
              effect.nameStartOffset + effect.nameLength,
              "allium.process.invariantViolation",
              `Rule '${effect.name}' sets ${entity}.status to '${target}' which could violate invariant '${inv.name}'. No guard prevents multiple entities from reaching this state simultaneously.`,
              "warning",
            ),
          );
        }
      }
    }
  }

  return findings;
}

function escapeRegex(value: string): string {
  return value.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
}
