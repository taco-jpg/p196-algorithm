import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";


function utf8(s){const o=[];for(let i=0;i<s.length;i++){let c=s.charCodeAt(i);if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+(d-0xdc00);i++;}else c=0xfffd;}else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;if(c<128)o.push(c);else if(c<2048)o.push(192|(c>>6),128|(c&63));else if(c<65536)o.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else o.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return o;}
function padded(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let s=24;s>=0;s-=8)b.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)b.push((lo>>>s)&255);return b;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function rol(x,n){return (x<<n)|(x>>>(32-n));} function ror(x,n){return (x>>>n)|(x<<(32-n));}
function sha1(data){const b=padded(data);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=h;for(let i=0;i<80;i++){let q,k;if(i<20){q=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){q=c^d^e;k=0x6ed9eba1;}else if(i<60){q=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{q=c^d^e;k=0xca62c1d6;}const t=(rol(a,5)+q+f+k+w[i])|0;f=e;e=d;d=rol(c,30);c=a;a=t;}h=h.map((v,i)=>(v+[a,c,d,e,f][i])|0);}return hex(h);}
function sha256(data){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const b=padded(data);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(ror(x,7)^ror(x,18)^(x>>>3))+w[i-7]+(ror(y,17)^ror(y,19)^(y>>>10)))|0;}let[a,c,d,e,f,g,j,l]=h;for(let i=0;i<64;i++){const t1=(l+(ror(f,6)^ror(f,11)^ror(f,25))+((f&g)^(~f&j))+k[i]+w[i])|0;const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&c)^(a&d)^(c&d)))|0;l=j;j=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}h=h.map((v,i)=>(v+[a,c,d,e,f,g,j,l][i])|0);}return hex(h);}
function pin(s){const b=typeof s==="string"?utf8(s):s;return {bytes:b.length,sha256:sha256(b),blob:sha1(utf8("blob "+b.length+"\0").concat(b))};}



function review(input,pin) {
  const checks=[];
  const check=(name,passed,detail)=>checks.push({name,passed:!!passed,...(detail===undefined?{}:{detail})});
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob});
  const old=input.original_source, selected=input.selected_source, audit=input.audit;
  const repair=JSON.parse(input.repair), failure=JSON.parse(input.original_failure);
  const prior=JSON.parse(input.prior_peer_map), report=JSON.parse(input.prior_peer_report);
  const expected={
  "original_source": {
    "bytes": 12073,
    "sha256": "86a09ea46df160ab733948709064fe4cf389ed593ea871b279e45bafd8f912b6",
    "git_blob": "e5429c357bc82ca86110b07ae172ed7d2c331872"
  },
  "selected_source": {
    "bytes": 12074,
    "sha256": "2b4a294c53a592f7c27745bed921dd0d50a523bca2813fb7a0d776f7b3cbf0f6",
    "git_blob": "89ee7618ce8840dc9a64ccec50ec635523bb9cb6"
  },
  "audit": {
    "bytes": 1801,
    "sha256": "696d42d59c1688e57aab8f7a864f2ca4e2feb54fcb587a0990ce4e0b9042c2cc",
    "git_blob": "d8722036e6cea6e508fce7ae2ec5d3b83bd8f4ad"
  },
  "repair": {
    "bytes": 2099,
    "sha256": "c519db56cc042f28aaaafceeb14e52016c266dc968a2e4243c0566e0d048166f",
    "git_blob": "852759e07b13aedd2df8e37db8ca2f5d1fe4f574"
  },
  "original_failure": {
    "bytes": 7235,
    "sha256": "88d8f91e6d25d18c3815a71d2f1de0a961b4572ec69bf4302938502d5069edd6",
    "git_blob": "d73def46fbaa8eb96ea38c5b10462f64b054a098"
  },
  "strict_log": {
    "bytes": 961,
    "sha256": "2bd5ce3e17a6fd078b9e59f1ad93fcdc4e53c2f7f6a0ad00ea5d08bc852af5e2",
    "git_blob": "78697e069f07f4fe89e7b385c5a29c247be0e14b"
  },
  "prior_peer_map": {
    "bytes": 2596,
    "sha256": "e2ea1831face9408067b211afb1d48542c02d9ef0793b1634b405ea65072a54c",
    "git_blob": "4e418bb5727e743f86ff0b1340433fd144cd165d"
  },
  "prior_peer_report": {
    "bytes": 30403,
    "sha256": "4c2b00bc796cf5362b89cdf92e06fd5400020f1b6fddf277b1af8be7919df7bf",
    "git_blob": "6e6f9957ed310e6ca07049935f3536522ba0184c"
  }
};
  for(const[name,p]of Object.entries(expected))check(name+" whole byte/SHA256/Git identity",equal(norm(pin(input[name])),p));
  const before="    (C z : Nat) (hC : C<19) (hz : z<2)\n";
  const after="    (C z : Nat) (_hC : C<19) (hz : z<2)\n";
  check("original binder line occurs exactly once",old.split(before).length===2);
  check("selected binder line occurs exactly once",selected.split(after).length===2);
  check("exact complete forward one-byte rename",old.replace(before,after)===selected);
  check("exact complete inverse one-byte rename",selected.replace(after,before)===old);
  const oldLines=old.split("\n"),newLines=selected.split("\n");
  const changed=oldLines.map((line,i)=>line!==newLines[i]?i+1:null).filter(x=>x!==null);
  check("sole changed physical line is 82",oldLines.length===newLines.length&&equal(changed,[82]));
  check("only one byte was added",pin(selected).bytes===pin(old).bytes+1);
  const start=old.indexOf("private theorem zero_high_one_source\n"),end=old.indexOf("private theorem two_zero_seventeen_source\n",start);
  const selectedStart=selected.indexOf("private theorem zero_high_one_source\n"),selectedEnd=selected.indexOf("private theorem two_zero_seventeen_source\n",selectedStart);
  const oldPrivate=old.slice(start,end),newPrivate=selected.slice(selectedStart,selectedEnd);
  check("private declaration and complete surrounding source are preserved",start>=0&&end>start&&old.slice(0,start)===selected.slice(0,selectedStart)&&old.slice(end)===selected.slice(selectedEnd));
  const proofMarker=":= by\n",oldProof=oldPrivate.slice(oldPrivate.indexOf(proofMarker)+proofMarker.length),newProof=newPrivate.slice(newPrivate.indexOf(proofMarker)+proofMarker.length);
  check("private theorem type differs only by bound variable spelling",newPrivate.slice(0,newPrivate.indexOf(proofMarker)).replace(after,before)===oldPrivate.slice(0,oldPrivate.indexOf(proofMarker)));
  check("explicit C<19 premise and binder position remain present",newPrivate.includes("(C z : Nat) (_hC : C<19) (hz : z<2)")&&newPrivate.includes("(reverse : SevenColumn.carry C z=1)")&&newPrivate.includes("(emission : 0=lowDigit C 0+lowDigit C z) : C=10"));
  check("entire private proof body is literal",oldProof===newProof);
  check("renamed binder is not referenced in the proof body",!/\b(?:hC|_hC)\b/.test(oldProof)&&!/\b(?:hC|_hC)\b/.test(newProof));
  const call="zero_high_one_source C z hC hz hy2 hv2";
  const uses=[...old.matchAll(/\bzero_high_one_source\b/g)];
  check("sole private caller remains the same positional application",uses.length===2&&old.split(call).length===2&&selected.split(call).length===2);
  check("no named hC application requires a caller repair",!/\(\s*hC\s*:=/.test(old)&&!/\(\s*hC\s*:=/.test(selected));
  const publicStart=old.indexOf("\ntheorem actual_two_zero_seventeen_impossible\n");
  const selectedPublicStart=selected.indexOf("\ntheorem actual_two_zero_seventeen_impossible\n");
  check("complete public source suffix is byte-identical",publicStart>=0&&old.slice(publicStart)===selected.slice(selectedPublicStart));
  const declarations=s=>[...s.matchAll(/^(theorem|def) ([A-Za-z_][A-Za-z_0-9]*)\b/gm)].map(m=>({kind:m[1],name:m[2]}));
  const publicDecls=declarations(old);
  check("same five public theorems and no predicate declarations",equal(publicDecls,declarations(selected))&&publicDecls.filter(x=>x.kind==="theorem").length===5&&publicDecls.filter(x=>x.kind==="def").length===0);
  const header=s=>s.slice(0,s.indexOf("private theorem actual_nongrowing_relation\n"));
  check("imports namespace opens macros and options are literal",header(old)===header(selected));
  check("no linter or warning policy was disabled",!/set_option\s+(?:linter\.unusedVariables|warningAsError)\s+false/.test(selected));
  check("repair record pins original selected audit and failure evidence",equal(norm(repair.source),expected.original_source)&&equal(norm(repair.selected_source),expected.selected_source)&&equal(norm(repair.audit),expected.audit)&&equal(norm(repair.original_outcome),expected.original_failure)&&equal(norm(repair.original_log),expected.strict_log));
  check("repair record describes this exact one-line delta",repair.line===82&&repair.original_line===before&&repair.selected_line===after&&repair.status==="EXACT_ONE_BYTE_PRIVATE_BINDER_REPAIR_NATIVE_PENDING"&&repair.native_actions===0);
  check("prior independent peer pins the original source and audit",equal(norm(prior.source),expected.original_source)&&equal(norm(prior.audit),expected.audit)&&equal(norm(report.source),expected.original_source)&&equal(norm(report.audit),expected.audit));
  check("prior complete peer report is the map-listed exact body",equal(norm(prior.files.find(x=>x.path==="review.json")),expected.prior_peer_report));
  check("prior 213/0 and 13 assessments are retained without rerun",prior.static_checks.passed===213&&prior.static_checks.failed===0&&prior.mathematical_assessments===13&&report.executed_static_checks.passed===213&&report.executed_static_checks.failed===0&&report.checks.length===213&&report.checks.every(x=>x.passed===true)&&report.mathematical_assessments.length===13&&report.mathematical_assessment_count===13&&report.new_findings.length===0);
  check("prior review roles and original source-only status remain literal",prior.reviewer==="/root"&&prior.candidate_author==="/root/issue_frontier"&&prior.status==="PASS_SOURCE_REVIEW_PENDING_ROOT_NATIVE"&&report.reviewer===prior.reviewer&&report.candidate_author===prior.candidate_author&&report.status===prior.status&&report.candidate_authorship===false);
  check("prior peer lists exact original complete source and audit",equal(norm(prior.files.find(x=>x.path==="selected_source.lean")),expected.original_source)&&equal(norm(prior.files.find(x=>x.path==="selected_audit.lean")),expected.audit)&&report.complete_payloads_checked===44&&report.public_full_types===5);
  check("unchanged audit has five full theorem checks and no predicate slots",([...audit.matchAll(/^#check /gm)]).length===5&&([...audit.matchAll(/^example /gm)]).length===0&&([...audit.matchAll(/:= rfl/g)]).length===0);
  const prints=s=>[...s.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
  check("all five source and audit axiom endpoints are unchanged",prints(old).length===5&&equal(prints(old),prints(selected))&&equal(prints(old),prints(audit))&&equal(prints(old),failure.endpoints));
  check("original outcome is a preserved failed strict gate only",failure.status==="FAILED_PRESERVED"&&failure.actions.length===1&&failure.actions[0].name==="strict-build"&&failure.actions[0].exit_code===1&&failure.actions[0].status==="failed"&&failure.actions[0].wall_timeout===false);
  check("original failure source audit log and warning policy are bound",equal(norm(failure.source),expected.original_source)&&equal(norm(failure.audit),expected.audit)&&failure.actions[0].log_sha256===expected.strict_log.sha256&&failure.actions[0].command.includes("-DwarningAsError=true"));
  check("recorded strict duration matches the reported failure",Math.abs(failure.actions[0].seconds-6.803175558)<1e-8);
  const log=input.strict_log,backtick=String.fromCharCode(96);
  check("the sole emitted error is the old unused hC at line82",([...log.matchAll(/: error:/g)]).length===1&&log.includes(":82:17: error: unused variable "+backtick+"hC"+backtick)&&!log.includes("sorryAx"));
  const logAxioms=[...log.matchAll(/'([^']+)' (?:depends on axioms: \[([\s\S]*?)\]|does not depend on any axioms)/g)].map(m=>({endpoint:m[1],axioms:m[2]?m[2].split(",").map(s=>s.trim()):[]}));
  check("all five original axiom prints are present and allowed without acceptance",logAxioms.length===5&&equal(logAxioms.map(x=>x.endpoint),prints(old))&&logAxioms.every(x=>x.axioms.every(a=>["propext","Quot.sound","Classical.choice"].includes(a))));
  const failed=checks.filter(x=>!x.passed);
  return {
    schema:"p196.sixteen-seven-zero.private-binder-delta-review.v1",
    status:failed.length?"DELTA_REVIEW_FINDING":"PASS_EXACT_PRIVATE_ALPHA_DELTA_NATIVE_PENDING",
    reviewer:"/root/lean_environment/retained169_scope_check",original_source_author:"/root/issue_frontier",delta_author:"/root",original_whole_peer_author:"/root",reviewer_prior_participation:"Prepared the original 1670 control capsule; did not author the mathematical source, the original full peer or this binder repair.",
    module:"P196.Direct196Overflow.BSixteenSevenZero",source:expected.selected_source,original_source:expected.original_source,audit:expected.audit,
    prior_whole_peer_map:expected.prior_peer_map,prior_whole_peer_report:expected.prior_peer_report,original_failure:expected.original_failure,original_log:expected.strict_log,repair:expected.repair,
    checks:{passed:checks.length-failed.length,failed:failed.length},check_records:checks,unresolved_findings:failed,
    delta:{line:82,old:before,new:after,added_bytes:1,private_theorem:"zero_high_one_source",private_proof_body:norm(pin(oldProof)),unchanged_public_suffix:norm(pin(old.slice(publicStart))),private_call:call,call_arguments:["C","z","hC","hz","hy2","hv2"]},
    fragment_identity_scope:"The private-proof and public-suffix pins are computed identities of exact source fragments; no separate fragment blob or native object is claimed.",
    retained_whole_peer:{passed:213,failed:0,assessments:13,rerun:false},full_theorems:5,predicate_signatures:0,predicate_bodies:0,axiom_endpoints:5,
    scope_assessments:[
      {id:"D01",status:"NO_FINDING",topic:"Private alpha change",assessment:"The added underscore changes only the unused explicit parameter name in zero_high_one_source. Its C<19 premise, position, remaining binders and conclusion are retained. No hypothesis is removed or weakened."},
      {id:"D02",status:"NO_FINDING",topic:"Proof and caller compatibility",assessment:"The complete private proof body is literal and contains no reference to hC or _hC. The only source call is the unchanged positional application zero_high_one_source C z hC hz hy2 hv2; no named hC argument requires repair."},
      {id:"D03",status:"NO_FINDING",topic:"Public and audit preservation",assessment:"Every byte from the first public theorem through the final axiom prints is literal, covering all five public theorem types/proofs. There are no public predicate declarations. Imports, namespace opens, options, macros and the complete full5 audit are unchanged. No new entry guard, witness choice, width, clock or fourth-coefficient condition is introduced."},
      {id:"D04",status:"NO_FINDING",topic:"Existing independent authority",assessment:"Root's original 213/0 plus 13-assessment source peer remains separately pinned and unchanged. This review checks only the one-byte repair and evidence bindings; it does not rerun or claim a new whole mathematical review."},
      {id:"D05",status:"NO_FINDING",topic:"Strict failure and pending retry",assessment:"The original receipt records one failed strict action with warning-as-error enabled, caused by the old unused hC binder. All five printed axiom sets were allowed, but that failed action remains unaccepted. This delta review performs no compiler or checker action and does not establish repaired native acceptance."}
    ],
    native_actions:0,checker_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,whole_source_peer_reruns:0,source_edits:0,git_ref_mutations:0,
    limits:"Static exact-byte alpha-delta review and preserved evidence binding only. Repaired elaboration and four-gate acceptance remain Root's responsibility."
  };
}

const root=path.dirname(fileURLToPath(import.meta.url));
const manifest=JSON.parse(fs.readFileSync(path.join(root,"review_inputs.json"),"utf8"));
const inputs={};
for(const row of manifest.files){
  if(typeof row.relative_path!=="string"||path.isAbsolute(row.relative_path)||row.relative_path.split("/").includes(".."))throw Error("invalid input path");
  const body=fs.readFileSync(path.join(root,row.relative_path),"utf8"),p=pin(body);
  if(p.bytes!==row.bytes||p.sha256!==row.sha256||p.blob!==row.git_blob)throw Error("input identity mismatch: "+row.name);
  inputs[row.name]=body;
}
const result=review(inputs,pin);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
process.exitCode=result.checks.failed?1:0;
