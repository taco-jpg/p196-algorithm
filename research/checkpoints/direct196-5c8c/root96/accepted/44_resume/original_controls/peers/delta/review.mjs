import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";


function utf8(s){const o=[];for(let i=0;i<s.length;i++){let c=s.charCodeAt(i);if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+(d-0xdc00);i++;}else c=0xfffd;}else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;if(c<128)o.push(c);else if(c<2048)o.push(192|(c>>6),128|(c&63));else if(c<65536)o.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else o.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return o;}
function padded(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let s=24;s>=0;s-=8)b.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)b.push((lo>>>s)&255);return b;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function rol(x,n){return (x<<n)|(x>>>(32-n));} function ror(x,n){return (x>>>n)|(x<<(32-n));}
function sha1(data){const b=padded(data);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=h;for(let i=0;i<80;i++){let q,k;if(i<20){q=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){q=c^d^e;k=0x6ed9eba1;}else if(i<60){q=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{q=c^d^e;k=0xca62c1d6;}const t=(rol(a,5)+q+f+k+w[i])|0;f=e;e=d;d=rol(c,30);c=a;a=t;}h=h.map((v,i)=>(v+[a,c,d,e,f][i])|0);}return hex(h);}
function sha256(data){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const b=padded(data);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(ror(x,7)^ror(x,18)^(x>>>3))+w[i-7]+(ror(y,17)^ror(y,19)^(y>>>10)))|0;}let[a,c,d,e,f,g,j,l]=h;for(let i=0;i<64;i++){const t1=(l+(ror(f,6)^ror(f,11)^ror(f,25))+((f&g)^(~f&j))+k[i]+w[i])|0;const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&c)^(a&d)^(c&d)))|0;l=j;j=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}h=h.map((v,i)=>(v+[a,c,d,e,f,g,j,l][i])|0);}return hex(h);}
function pin(s){const b=typeof s==="string"?utf8(s):s;return {bytes:b.length,sha256:sha256(b),blob:sha1(utf8("blob "+b.length+"\0").concat(b))};}



function review(F,pin,EXPECTED) {
  const checks=[];
  const check=(name,ok)=>checks.push({name,passed:Boolean(ok)});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob});
  for(const [name,p] of Object.entries(EXPECTED)) check("complete input identity: "+name,eq(norm(pin(F[name])),norm(p)));
  const O=F.audit_original,N=F.audit_selected,S=F.source;
  const R=JSON.parse(F.repair),P0=JSON.parse(F.plan_original),P1=JSON.parse(F.plan_selected);
  const U=JSON.parse(F.outcome),C=JSON.parse(F.config),M=JSON.parse(F.whole_peer_map),H=JSON.parse(F.whole_peer_report);
  const removed=R.removed_literal,at=O.indexOf(removed);
  const occurrences=(s,x)=>s.split(x).length-1;
  const endpoints=[
    "Direct196Overflow.BFourFourZeroTwoReturn.actual_thirteen_zero_zero_impossible",
    "Direct196Overflow.BFourFourZeroTwoReturn.previous_four_four_zero_or_two",
    "Direct196Overflow.BFourFourZeroTwoReturn.FourFourEarlierAt"
  ];
  const stripComments=s=>{
    let out="",i=0,depth=0;
    while(i<s.length){
      if(depth){if(s.startsWith("/-",i)){depth++;i+=2;}else if(s.startsWith("-/",i)){depth--;i+=2;}else{i++;}continue;}
      if(s.startsWith("/-",i)){depth=1;i+=2;out+=" ";continue;}
      if(s.startsWith("--",i)){while(i<s.length&&s[i]!=="\n")i++;out+=" ";continue;}
      if(s[i]==='"'){let j=i+1;while(j<s.length){if(s[j]==="\\"){j+=2;continue;}if(s[j++]==='"')break;}out+=s.slice(i,j);i=j;continue;}
      out+=s[i++];
    }
    if(depth)throw Error("Unclosed comment");
    return out;
  };
  const tokens=s=>stripComments(s).match(/[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+|:=|=>|->|←|→|[^\s]/gu)||[];
  function applyPatch(input,reverse=false){
    const lines=F.patch.split("\n"),h=/^@@ -(\d+),(\d+) \+(\d+),(\d+) @@$/.exec(lines[2]);
    if(!h||lines.filter(x=>x.startsWith("@@")).length!==1)throw Error("Expected exact single hunk");
    const original=input.split("\n"),start=Number(reverse?h[3]:h[1])-1;
    let i=start,oldCount=0,newCount=0;const body=[];
    for(const line of lines.slice(3)){
      if(!line)continue;
      let kind=line[0];const value=line.slice(1);
      if(reverse&&kind==="+")kind="-";else if(reverse&&kind==="-")kind="+";
      if(kind===" "||kind==="-"){
        if(original[i]!==value)throw Error("Patch context differs");
        i++;oldCount++;
      }
      if(kind===" "||kind==="+"){body.push(value);newCount++;}
      if(![" ","+","-"].includes(kind))throw Error("Unexpected hunk record");
    }
    if(oldCount!==Number(reverse?h[4]:h[2])||newCount!==Number(reverse?h[2]:h[4]))throw Error("Hunk count differs");
    return original.slice(0,start).concat(body,original.slice(i)).join("\n");
  }
  check("unique exact153-byte deletion and selected size",pin(removed).bytes===153&&R.removed_bytes===153&&occurrences(O,removed)===1&&pin(O).bytes-pin(N).bytes===153);
  check("whole forward deletion",at>=0&&O.slice(0,at)+O.slice(at+removed.length)===N);
  check("whole inverse reinsertion",at>=0&&N.slice(0,at)+removed+N.slice(at)===O);
  check("published unified patch forward and inverse",applyPatch(O)===N&&applyPatch(N,true)===O);
  check("deleted text is only the misplaced documentation comment and separator",/^\n\n\/-- [\s\S]* -\/$/.test(removed)&&occurrences(removed,"/--")===1&&occurrences(removed,"-/")===1);
  check("entire noncomment token stream unchanged",eq(tokens(O),tokens(N)));
  const beforeCheck=s=>s.slice(0,s.indexOf("#check"));
  const beforeExample=s=>s.slice(0,s.indexOf("\nexample "));
  check("imports opens and options unchanged",beforeCheck(O)===beforeCheck(N));
  check("both full theorem types and predicate signature literal",beforeExample(O)===beforeExample(N)&&occurrences(N,"#check (")===3);
  const printLines=s=>s.split("\n").filter(x=>x.startsWith("#print axioms "));
  check("three axiom endpoints remain exact and source-bound",eq(printLines(O),printLines(N))&&eq(printLines(N),endpoints.map(x=>"#print axioms "+x))&&eq(printLines(S),printLines(N)));
  check("example binders left side and rfl assertion retained",N.slice(N.indexOf("\nexample "),N.indexOf("\n    (v<2"))===O.slice(O.indexOf("\nexample "),O.indexOf("\n    (v<2"))&&occurrences(N,"example ")===1&&occurrences(N,") := rfl")===1);
  const ds=S.indexOf("def FourFourEarlierAt "),bs=S.indexOf(":=",ds)+2,de=S.indexOf("\n\n/-- Preserve both modes",bs);
  const body=S.slice(bs,de).trim(),rs=N.indexOf("\n    (v<2")+5,re=N.indexOf(" := rfl",rs),rhs=N.slice(rs,re);
  check("complete selected predicate RHS equals exact source body",ds>=0&&de>bs&&eq(tokens(rhs),["(",...tokens(body),")"]));
  check("misplaced documentation removed from the complete equality",!N.includes("/--")&&N.includes("columnSum r R 3=0)))) := rfl"));
  const stack=[],pairs={")":"(","]":"[","}":"{","⟩":"⟨"};let balanced=true;
  for(const t of tokens(N)){if(["(","[","{","⟨"].includes(t))stack.push(t);else if(t in pairs&&stack.pop()!==pairs[t])balanced=false;}
  check("selected audit delimiters balanced",balanced&&stack.length===0);
  const projected=JSON.parse(JSON.stringify(P0));projected.target.audit=P1.target.audit;
  check("plan changes only selected audit record",eq(projected,P1));
  check("literal127-provider128-node selection retained",P0.provider_count===127&&P1.provider_count===127&&P0.p196_node_count===128&&P1.p196_node_count===128&&eq(P0.providers,P1.providers)&&eq(P0.full_graph_order,P1.full_graph_order));
  check("source identity unchanged across plan repair outcome and original peer",[P0.target.source,P1.target.source,R.source,U.source,M.source,H.source].every(x=>eq(norm(x),norm(pin(S)))));
  check("old and selected audit identities are distinct and correctly bound",eq(norm(R.original_audit),norm(pin(O)))&&eq(norm(U.audit),norm(pin(O)))&&eq(norm(P0.target.audit),norm(pin(O)))&&eq(norm(R.selected_audit),norm(pin(N)))&&eq(norm(P1.target.audit),norm(pin(N))));
  check("compiled object pin retained exactly",eq(U.object,R.compiled_object)&&U.object.bytes===2200024&&U.object.sha256==="2656e14c92ba7691491f163a2ebc73447f0a430af152851365cd51628edd1f84"&&U.object.git_blob==="48549e3343b29ebcccf74af4ac3b142bb984ef9a");
  check("full2 plus one predicate and three endpoint counts retained",[P0.target,P1.target].every(x=>x.full_theorem_assertions===2&&x.definition_signatures===1&&x.definition_body_assertions===1&&x.axiom_endpoint_count===3)&&eq(P1.target.theorem_endpoints,endpoints.slice(0,2))&&eq(P1.target.definition_endpoints,endpoints.slice(2)));
  check("original failure status and exact four-action order preserved",U.status==="FAILED_PRESERVED"&&U.actions.length===4&&eq(U.actions.map(x=>x.name),["strict-build","official-same-object-replay","imported-axiom-audit","full-type-audit"]));
  check("original first three gates passed and fourth failed",[...U.actions.slice(0,3)].every(x=>x.status==="passed"&&x.exit_code===0&&x.wall_timeout===false)&&U.actions[3].status==="failed"&&U.actions[3].exit_code===1&&U.actions[3].wall_timeout===false);
  check("repair preserves original action records literally",eq(R.preserved_successes,U.actions.slice(0,3))&&eq(R.preserved_failure,U.actions[3]));
  check("failed fourth log matches exact action and repair pins",pin(F.failed_log).sha256===U.actions[3].log_sha256&&eq(norm(pin(F.failed_log)),norm(R.original_failed_log))&&eq(norm(pin(F.outcome)),norm(R.original_outcome)));
  check("failed log diagnoses doc-comment parsing and following delimiter",F.failed_log.includes("unexpected token '/--'; expected ')', ',' or ':'")&&F.failed_log.includes("unexpected token ')'")&&(F.failed_log.match(/: error:/g)||[]).length===2&&!F.failed_log.includes("sorryAx"));
  check("original endpoint axioms remain allowed",eq(Object.keys(U.axioms),endpoints)&&Object.values(U.axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
  check("original whole peer1339 and23 assessments retained as historical",M.checks.passed===1339&&M.checks.failed===0&&H.checks_passed===1339&&H.checks_failed===0&&H.mathematical_assessments.length===23&&eq(norm(M.audit),norm(pin(O)))&&eq(norm(H.audit),norm(pin(O))));
  check("original controller binds that same original whole peer",C.source_peers.some(x=>eq(norm(x),norm(pin(F.whole_peer_map))))&&C.source_peer_payloads.some(x=>eq(norm(x),norm(pin(F.whole_peer_report))))&&eq(norm(U.contract),norm(pin(F.config))));
  check("repair makes no new native or source/provider claim",R.new_native_actions===0&&R.source_changed===false&&R.theorem_statements_changed===false&&R.predicate_fields_changed===false&&R.providers_changed===false&&R.status==="AUDIT_REPAIR_SOURCE_OBJECT_UNCHANGED_PENDING_PEER_AND_FOURTH_GATE"&&R.p196_status==="UNDECIDED");
  const failed=checks.filter(x=>!x.passed);
  return {
    schema:"p196.four-four.audit-doc-comment.delta-peer.v1",
    status:failed.length?"DELTA_FINDING":"INDEPENDENT_AUDIT_DELTA_PASS_FOURTH_GATE_PENDING",
    reviewer:"/root/lean_environment/retained169_scope_check",
    candidate_author:"/root",repair_author:"/root",independent_review:true,
    scope:"153-byte audit-only documentation-comment deletion; not a repeated whole-source mathematical peer.",
    disclosure:"Reviewer authored the separate portable127 authority wrapper, but did not author the classifier, its audit, this repair, or the original1339 source peer.",
    checks:{passed:checks.length-failed.length,failed:failed.length},records:checks,unresolved_findings:failed,
    source:norm(pin(S)),original_audit:norm(pin(O)),selected_audit:norm(pin(N)),
    original_plan:norm(pin(F.plan_original)),selected_plan:norm(pin(F.plan_selected)),
    original_whole_peer:{map:norm(pin(F.whole_peer_map)),report:norm(pin(F.whole_peer_report)),checks:1339,assessments:23,
      missed_parser_issue:"The earlier peer accepted the audit at the source/text level but missed the misplaced /-- documentation token inside the predicate equality. The actual fourth gate failed on it. The original peer and failure remain unchanged; this delta does not relabel that gate as passed."},
    deletion:{bytes:153,byte_offset:pin(O.slice(0,at)).bytes,character_offset:at,literal:removed,forward_inverse_exact:failed.length===0},
    compiled_object:R.compiled_object,
    preserved_actions:U.actions.map(x=>({name:x.name,status:x.status,exit_code:x.exit_code,wall_timeout:x.wall_timeout,seconds:x.seconds,log_sha256:x.log_sha256})),
    full_theorem_assertions:2,definition_signatures:1,definition_body_assertions:1,axiom_endpoints:3,
    limitations:["No Lean parser/elaborator or native checker was run by this reviewer.","The original object pin was joined from exact outcome/repair records; raw object bytes were not downloaded or rehashed in this delta review.","Successful first-three action statuses are read from the exact original outcome, not replayed.","The corrected fourth gate is still pending; any later acceptance must add its actual receipt while preserving this original failed fourth gate."],
    native_actions:0,target_context_mutations:0,candidate_edits:0,accepted_provider_rebuilds:0,accepted_provider_replays:0
  };
}

const root=path.dirname(fileURLToPath(import.meta.url));
const spec=JSON.parse(fs.readFileSync(path.join(root,"input_manifest.json"),"utf8"));
const F={},E={};
for(const row of spec.files){
  if(path.isAbsolute(row.relative_path)||row.relative_path.split("/").includes(".."))throw Error("Invalid review input path");
  const body=fs.readFileSync(path.join(root,row.relative_path),"utf8"),actual=pin(body);
  if(actual.bytes!==row.bytes||actual.sha256!==row.sha256||actual.blob!==row.git_blob)throw Error("Review input identity differs: "+row.name);
  F[row.name]=body;E[row.name]=row;
}
const result=review(F,pin,E);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
process.exitCode=result.checks.failed?1:0;
