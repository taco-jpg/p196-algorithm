// SOURCE ONLY: inert startup under the exact continuation engine flags and process limits.
const expected = ["--max-old-space-size=4096", "--stack_size=262144"];
if (process.version !== "v20.19.0" || process.platform !== "linux" || process.arch !== "x64" ||
    JSON.stringify(process.execArgv) !== JSON.stringify(expected))
  throw new Error("EXACT_NODE_STARTUP_CONFIGURATION");
const record = {
  schema: "p196.original196.recurrent_product_continuation0001.startup.v1",
  status: "NODE_STARTED_WITH_EXACT_VERSION_AND_FLAGS",
  version: process.version, versions: process.versions,
  platform: process.platform, arch: process.arch, execArgv: process.execArgv,
  executable: process.execPath, pid: process.pid,
  input_reads: 0, input_parses: 0, factory_calls: 0, continuation_calls: 0,
  proof_acceptance: false
};
process.stdout.write(JSON.stringify(record) + "\n");
