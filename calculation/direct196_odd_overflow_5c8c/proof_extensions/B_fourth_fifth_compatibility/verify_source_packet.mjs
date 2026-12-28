import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { fileURLToPath } from "node:url";

const base=path.dirname(fileURLToPath(import.meta.url));
const project=path.resolve(base,"../../../..");
const sha=s=>crypto.createHash("sha256").update(s).digest("hex");
const git=s=>crypto.createHash("sha1").update(Buffer.from("blob "+Buffer.byteLength(s)+"\0")).update(s).digest("hex");
const read=n=>fs.readFileSync(path.join(base,n),"utf8");
const source=read("BFourthFifthCompatibility.lean.txt");
const audit=read("BFourthFifthCompatibility.full5.audit.lean.txt");
const types=JSON.parse(read("public_types.json")).types;
const deps=JSON.parse(read("dependencies.json"));
const foreign=JSON.parse(read("foreign_interfaces.json"));
const original=JSON.parse(fs.readFileSync(path.join(project,deps.original323_authority.path),"utf8"));
const checks=[];
const check=(name,pass,details={})=>checks.push({name,pass:Boolean(pass),...details});
const norm=s=>s.replace(/\b_(h\w*)\b/g,"$1").replace(/Direct196Overflow\.ZeroGapB\./g,"ZeroGapB.").replace(/\s+/g,"");
const publicNames=[...source.matchAll(/^theorem (\w+)\b/gm)].map(m=>m[1]);
const axiomNames=[...source.matchAll(/^#print axioms (\w+)$/gm)].map(m=>m[1]);
const auditChecks=[...audit.matchAll(/^#check \(([\w.]+) :\n([\s\S]*?)\)\n(?=\n#(?:check|print)|\s*$)/gm)];
check("five public theorems",publicNames.length===5);
check("exact source axiom-report names",JSON.stringify(axiomNames)===JSON.stringify(publicNames));
check("five complete typed audit checks",auditChecks.length===5);
check("five audit axiom reports",(audit.match(/^#print axioms /gm)||[]).length===5);
for(let i=0;i<types.length;i++){
 const t=types[i],a=auditChecks[i];
 check("whole audit type matches "+t.name,!!a&&a[1]===t.fully_qualified_name&&norm(a[2])===norm("∀ "+t.binders+", "+t.result));
 check("source header matches "+t.name,source.includes(t.source_header+" := by"));
}
check("audit proof binders have underscore names",!auditChecks.some(a=>/\((h\w*)\s*:/.test(a[2])));
check("audit ZeroGapB owners are qualified",!/(?<!Direct196Overflow\.)\bZeroGapB\./.test(audit));
check("only accepted BFifthActual imported",JSON.stringify([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.Direct196Overflow.BFifthActual"]));
check("strict source options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
check("strict audit options",audit.includes("set_option autoImplicit false")&&audit.includes("set_option Elab.async false"));
check("no proof escape or new executable census",!/(?:^|\n)\s*(?:axiom|unsafe|opaque)\b|\b(?:sorry|admit|native_decide|run_tac)\b|decide \+kernel/.test(source));
const rawBody=fs.readFileSync(path.join(project,deps.original323_authority.path),"utf8");
check("exact saved original323 authority",sha(rawBody)===deps.original323_authority.sha256);
for(const r of deps.references){
 const body=read(r.local_copy),entry=original[r.module];
 check("whole immutable source pin "+r.module,Buffer.byteLength(body)===r.bytes&&sha(body)===r.sha256&&git(body)===r.git_blob);
 check("selected source agrees with original323 "+r.module,!!entry&&entry.source_sha256===r.sha256);
}
check("thirteen exact foreign headers",foreign.interfaces.length===13);
for(const f of foreign.interfaces){
 const r=deps.references.find(x=>x.module===f.module);
 check("exact header "+f.name,!!r&&r.git_blob===f.source_git_blob&&read(r.local_copy).includes(f.source_header+" := by"));
}
const triple=source.slice(source.indexOf("theorem same_actual_fourth_column_choices"),source.indexOf("theorem late_one_eight_seventeen_fourth_choices"));
check("supplied triple uses existing canonical U directly",triple.includes("(t-4) (L-1) u (by omega) (by omega) hrows.2.2 hUp"));
check("supplied triple does not select a new canonical predecessor",!triple.includes("previous_one_eight_seventeen"));
const wrapper=source.slice(source.indexOf("theorem actual_B_third_fourth_choices"),source.indexOf("#print axioms fourth_column_choices_of_upper_bound"));
check("current-B wrapper calls previous_three once",(wrapper.match(/ZeroGapBThirdActual\.previous_three_B_prefixes/g)||[]).length===1);
check("current-B wrapper classifies its same g",wrapper.includes("late_one_eight_seventeen_fourth_choices (t-3) L g"));
check("current-B wrapper retains exact original witness tuple",wrapper.includes("⟨hb11,e,f,g,he,hf,hg,hce,hcf,hcg,hpe,hpf,hpg,hwidth,hchoices⟩"));
const files=[];
function walk(dir,rel=""){
 for(const n of fs.readdirSync(dir).sort()){
  const p=path.join(dir,n),r=path.join(rel,n);
  if(fs.statSync(p).isDirectory())walk(p,r);
  else if(!["source_checks.json","manifest.json"].includes(r)){
   const body=fs.readFileSync(p);
   files.push({path:r,bytes:body.length,sha256:sha(body),git_blob:git(body)});
  }
 }
}
walk(base);
const report={schema:"p196.b-fourth-fifth-compatibility.static-source-checks.v1",status:"SOURCE_ONLY_UNCOMPILED",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,files,limits:["Only byte, full-header, option and source-structure checks were executed.","No Lean, Python, fixture, finite table, native, original endpoint, or ref action was executed.","Mathematical correctness and elaboration require independent review and later native acceptance."]};
process.stdout.write(JSON.stringify(report,null,2)+"\n");
if(report.failed)process.exitCode=1;
