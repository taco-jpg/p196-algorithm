import { createRequire } from "node:module";
const require = createRequire(import.meta.url);
const { runReturned } = require("./run_returned_runner.cjs");
process.stdout.write(JSON.stringify(runReturned(), null, 2) + "\n");
