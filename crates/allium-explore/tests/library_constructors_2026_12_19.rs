//! A library component matching its own library's constructors in a handler arm, created by the
//! spec directly (found 2026-12-19 writing item 34): its library's types reach the composition
//! as a provider's do.

use allium_explore::ledger::{run_with, LibrarySource, Options, Request};
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const B: &str = "library b

type Answer = paid(n : Natural) | refused(n : Natural)

component Sender(out : Outgoing(Answer))
  state sent : Natural := 0

  action send
    () -> when sent < 1
          then out.send(paid(1))
               sent := sent + 1
          end
  end
end

component Receiver(inbox : Incoming(Answer))
  state got : Natural := 0

  on inbox.receive
    paid(_) -> got := got + 1
    refused(_) -> ()
  end
end
";

const SPEC: &str = "import b refer [Answer, Sender, Receiver]

component Bank
  q = queue(Answer, capacity := unbounded)
  s = Sender(out := q)
  r = Receiver(inbox := q)
end

def production = Bank
";

#[test]
fn through_an_import() {
    let lib = LoadedLibrary { name: "b".into(), version: 1, uses: Vec::new(), file: PathBuf::from("b/b.allium"), text: B.into() };
    let loaded = Loaded { project: PathBuf::from("."), direct: vec!["b".into()], libraries: vec![lib] };
    run_with(SPEC, &Options { imports: Some(loaded), ..Options::default() }, &Request::default()).unwrap_or_else(|e| panic!("{}", e.join("\n")));
}

#[test]
fn as_a_library_file_given_directly() {
    let spec = SPEC.replace("import b refer [Answer, Sender, Receiver]\n", "");
    let opts = Options { libraries: vec![LibrarySource { name: "b.allium".into(), text: B.into() }], ..Options::default() };
    run_with(&spec, &opts, &Request::default()).unwrap_or_else(|e| panic!("{}", e.join("\n")));
}
