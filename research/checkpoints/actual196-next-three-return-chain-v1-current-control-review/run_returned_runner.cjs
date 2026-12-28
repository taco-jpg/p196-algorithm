
/* Usage: node run_returned_runner.cjs INPUT_BODIES.json
 * INPUT_BODIES.json maps refNNN to complete immutable ordinary file text.
 * The CLI reads existing files only and executes no child process or network call.
 */
const fs=require("node:fs"),path=require("node:path");
const root=__dirname,read=n=>fs.readFileSync(path.join(root,n),"utf8");
const scriptNames=["hash_runtime.js","review_helpers.js","check_program_graph.js","check_current_api.js","check_cache_binding.js","check_restoration.js","check_report.js","run_review.cjs"];
(async()=>{const {reproduce}=await import("./reproduce.mjs");const payload={manifest:JSON.parse(read("INPUT_REFERENCES.json")),bodies:JSON.parse(fs.readFileSync(process.argv[2],"utf8")),actualMetadata:JSON.parse(read("ACTUAL_GIT_METADATA.json")),report:JSON.parse(read("COMBINED_REVIEW.json")),base:JSON.parse(read("BASE.json")),scripts:Object.fromEntries(scriptNames.map(n=>[n,read(n)]))};process.stdout.write(JSON.stringify(reproduce(payload),null,2)+"\n");})().catch(e=>{process.stderr.write(String(e.stack||e)+"\n");process.exitCode=1;});
