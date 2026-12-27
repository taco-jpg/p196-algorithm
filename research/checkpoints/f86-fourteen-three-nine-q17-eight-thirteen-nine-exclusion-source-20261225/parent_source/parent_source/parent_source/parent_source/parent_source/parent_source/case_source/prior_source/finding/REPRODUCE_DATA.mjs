import fs from "node:fs";
import path from "node:path";
const root = process.argv[2], output = process.argv[3];
if (!root || !output) throw new Error("Usage: node REPRODUCE_DATA.mjs PACKET OUTPUT_JSON");
const read = p => fs.readFileSync(path.join(root,p),"utf8");
const recipe = JSON.parse(read("DATA_INPUT_RECIPE.json"));
const files = Object.fromEntries(recipe.files.map(p=>[p,read(p)]));
const H = new Function(read(recipe.helper_file)+"\nreturn {utf8,sha1bytes,sha256bytes,fingerprint,canon};")();
const verify = new Function(read(recipe.checker_file)+"\nreturn verifyStaticCaseCopy;")();
const report = verify(files,H), text = JSON.stringify(report,null,2)+"\n";
fs.writeFileSync(output,text);
if (text !== read(recipe.expected_report)) throw new Error("Saved complete DATA report differs");
if (report.failed_count || report.check_count !== recipe.expected_check_count) throw new Error("DATA check failure");
process.stdout.write(JSON.stringify({status:report.status,checks:report.check_count,failed:report.failed_count})+"\n");

