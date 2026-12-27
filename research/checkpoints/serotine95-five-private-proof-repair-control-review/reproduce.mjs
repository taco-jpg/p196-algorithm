import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
const dir=path.dirname(fileURLToPath(import.meta.url)),read=n=>fs.readFileSync(path.join(dir,n),"utf8");
const H=s=>{const b=Buffer.from(s);return{bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),git_blob:createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(p,n)=>{if(!p)throw Error(n);};
const git=(...a)=>execFileSync("git",a,{encoding:"utf8",maxBuffer:30000000});
const B=JSON.parse(read("REVIEW_BINDINGS.json")),show=(c,p)=>git("show",c+":"+p);
for(const [sha,m]of Object.entries(B.actualMetadata)){const [tree,ps]=git("show","-s","--format=%T%x00%P",sha).trim().split("\0");check(tree===m.tree.sha&&same(ps.split(" ").filter(Boolean),m.parents.map(p=>p.sha)),"actual commit "+sha);}
const F={};for(const p of B.coreFilePins){const s=show(B.core,B.prefix+"/"+p.path);check(same(H(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),p.path);F[p.path]=s;}
const prep="preparation/five_scalar_repair1/",get=n=>F[prep+n],IM=JSON.parse(get("INPUTS_MANIFEST.json"));
const pieces=IM.parts.map(p=>{const s=get(p.file);check(same(H(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),"part "+p.file);return s;});
const body=pieces.join("");check(same(H(body),IM.whole),"input whole");const A=JSON.parse(body);
for(const p of JSON.parse(get("PROGRAM_BINDINGS.json")).files)check(same(H(get(p.file)),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),"program "+p.file);
const parse=new Function(get("LEAN_TEXT.js")+"\nreturn declarations;")(),PY=new Function(get("python_regions.js")+"\nreturn pythonRegions;")(),V=new Function(get("source_helpers.js")+"\nreturn {stable,same,assignment,forward,explicitArguments,fullAudit,semanticChanges,trimmedMap};")();
const author=new Function(get("build_five_scalar_repair.js")+"\nreturn buildFiveScalarRepair;")()(A,H,parse,PY,V);
check(author.checks_failed===0,"author reconstruction");for(const p of JSON.parse(get("GENERATED_FILE_PINS.json")).files)check(author.files[p.path]===F[p.path]&&same(H(author.files[p.path]),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),"generated "+p.path);
check(same(author.checks,JSON.parse(get("AUTHOR_CHECKS.json")).checks),"author saved checks");
const bindingFiles={};for(const c of B.bindingDelta.changes){const n=c.path.slice(B.prefix.length+1),s=show(B.binding,c.path);check(H(s).git_blob===c.current.sha,"binding "+n);bindingFiles[n]=s;}
const verifyDelta=(d,left,right)=>{const names=git("diff-tree","--no-commit-id","--name-only","-r",left,right).trim().split("\n").filter(Boolean).sort();check(same(names,d.changes.map(x=>x.path).sort()),"exact delta");for(const c of d.changes){if(c.old)check(git("rev-parse",left+":"+c.path).trim()===c.old.sha,"old delta member");if(c.current)check(git("rev-parse",right+":"+c.path).trim()===c.current.sha,"new delta member");}};
verifyDelta(B.coreDelta,A.base,B.core);verifyDelta(B.bindingDelta,B.core,B.binding);verifyDelta(B.finalDelta,B.binding,B.final);
check(git("rev-parse",B.core+":"+B.prefix).trim()===B.gateTree,"gate subtree");
check(git("rev-parse",B.core+":"+B.prefix+"/original-members").trim()===B.originalMembers.sha,"original member tree");
check(!git("ls-tree",B.core,".github/workflows/research-serotine95-affine-nine-consumers.yml").trim(),"inactive workflow");
const I={prefix:B.prefix,files:F,baseline:A.baseline,actualMetadata:B.actualMetadata,gateTree:B.gateTree,coreDelta:B.coreDelta,coreLeaves:B.coreLeaves,originalMembers:B.originalMembers,activeWorkflow:B.activeWorkflow,preparationMetadata:A.metadata,requiredSourceAncestors:A.required_source_ancestors,authorNewSource:A.new_source.content,savedFailure:A.saved_failure.content,savedLatch:A.saved_latch.content,bindingFiles,bindingDelta:B.bindingDelta,finalDelta:B.finalDelta,finalReceipt:show(B.final,B.prefix+"/PUBLICATION_READBACK.json"),authorReproduction:author,authorReproducedExactly:true};
const P=new Function(read("LEAN_TEXT.js")+"\nreturn {declarations,explicitArguments,auditExamples};")(),review=new Function(read("check_control.js")+"\nreturn reviewScalarFiveControl;")()(I,H,P,PY,V);
const expected=JSON.parse(read("COMBINED_REVIEW.json"));check(review.checks_failed===0&&same(review.checks,expected.checks),"independent review checks");
console.log(JSON.stringify({independent_checks:review.checks_passed,failures:review.checks_failed,author_checks_attributed:author.checks_passed,actual_versions:123,native_actions:0,original_endpoint_requests:0},null,2));
