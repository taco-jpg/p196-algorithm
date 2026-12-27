"use strict";
const fs=require("fs"),path=require("path"),vm=require("vm");
const root=path.resolve(process.argv[2]||"."),out=process.argv[3];
if(!out)throw Error("Usage: node REPRODUCE_DATA.cjs REVIEW_ROOT OUTPUT_JSON");
const read=p=>fs.readFileSync(path.join(root,p),"utf8"),recipe=JSON.parse(read("DATA_INPUT_RECIPE.json"));
const helper=read(recipe.hash_helper.file),H=vm.runInNewContext(helper+"\n({fingerprint,canon,utf8})",Object.create(null));
const exact=(s,b)=>{const x=H.fingerprint(s);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(x[k]!==b[k])throw Error("Input mismatch "+b.file+" / "+k);};
exact(helper,recipe.hash_helper);
const files={},reference={},bindings={};
for(const r of recipe.files){files[r.key]=read(r.file);exact(files[r.key],r);bindings[r.key]=r;}
for(const r of recipe.reference){reference[r.key]=read(r.file);exact(reference[r.key],r);}
const checker=read(recipe.checker.file),expected=read(recipe.expected.file);exact(checker,recipe.checker);exact(expected,recipe.expected);
const check=vm.runInNewContext(checker+"\nreviewTwentiethBootstrapFailure",Object.create(null));
const report=check({files,reference,bindings},H),text=H.canon(report)+"\n";fs.writeFileSync(out,text);
if(text!==expected||report.failed.length)throw Error("Failure-review DATA differs from frozen report");
process.stdout.write(JSON.stringify({status:report.status,checks:report.check_count,guard_atoms_passed:report.guard_atoms_passed,guard_atoms_failed:report.guard_atoms_failed,report:H.fingerprint(text)})+"\n");
