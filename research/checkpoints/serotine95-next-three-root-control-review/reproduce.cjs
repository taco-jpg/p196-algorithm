const fs=require("fs"),vm=require("vm"),path=require("path"); const root=__dirname;
const box={};vm.createContext(box);for(const name of["evidence_utilities.js","python_regions.js","review_controls.js"])vm.runInContext(fs.readFileSync(path.join(root,name),"utf8"),box);
const manifest=JSON.parse(fs.readFileSync(path.join(root,"INPUT_CHUNKS.json"),"utf8"));
const raw=manifest.parts.map(p=>fs.readFileSync(path.join(root,p.path),"utf8")).join("");
const U=box.makeEvidenceUtilities(),G=box.defsGitBlob,P=box.pythonRegions; const result=box.reviewNextThree(JSON.parse(raw),U,G,P);
const expected=JSON.parse(fs.readFileSync(path.join(root,"ROOT_CONTROL_REVIEW.json"),"utf8"));
if(JSON.stringify(result)!==JSON.stringify(expected))throw Error("review output mismatch");
if(result.checks_failed)throw Error("blocked control review");
process.stdout.write(JSON.stringify({status:result.status,passed:result.checks_passed,failed:result.checks_failed})+"\n");
