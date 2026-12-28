# Reproduce the author checks

At a checkout containing this packet, run `node author_checks/reproduce.mjs` from this directory’s parent. The complete77-file (manifest-defined) current UTF-8 input set is preserved under the packet; baseline controller and actual cache tree are included explicitly. This executes JavaScript source/data checks only. It does not invoke the Python controller, Lean, a native checker, an original endpoint, or an opaque saved member. Current source checks1949/0 were executed in the available JavaScript runtime; Node CLI was not invoked here.
