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



function expandPredicates(registry, rootName) {
  let serial=0;
  const trace=[];
  const names=Object.keys(registry);
  const pattern=new RegExp("\\b("+names.join("|")+")\\b","g");
  function term(text,start){
    let p=start;while(/\s/.test(text[p]||"")&&p<text.length)p++;
    if(text[p]==="("){let d=0,q=p;for(;q<text.length;q++){if(text[q]==="(")d++;else if(text[q]===")"){d--;if(d===0)return{value:text.slice(p,q+1),end:q+1};}}throw Error("unclosed argument");}
    const m=/^[A-Za-z_][A-Za-z0-9_']*/.exec(text.slice(p));
    if(!m)throw Error("unsupported predicate argument "+text.slice(p,p+40));
    return{value:m[0],end:p+m[0].length};
  }
  function expand(name,args){
    const def=registry[name];if(!def||args.length!==def.params.length)throw Error("arity "+name);
    const id=++serial;
    const substitution=Object.fromEntries(def.params.map((p,i)=>[p,args[i]]));
    for(const p of def.bound)substitution[p]=p+"__"+id;
    let body=def.body.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,w=>substitution[w]??w);
    trace.push({name,arguments:args,bound_renaming:Object.fromEntries(def.bound.map(p=>[p,substitution[p]]))});
    while(true){
      pattern.lastIndex=0;const m=pattern.exec(body);if(!m)break;
      const child=registry[m[1]],terms=[];let end=m.index+m[0].length;
      for(let i=0;i<child.params.length;i++){const a=term(body,end);terms.push(a.value);end=a.end;}
      body=body.slice(0,m.index)+"("+expand(m[1],terms)+")"+body.slice(end);
    }
    return body;
  }
  const body=expand(rootName,registry[rootName].params);
  return{body,trace};
}
function validate(F,pin,expandPredicates) {
  const checks=[],check=(name,passed)=>checks.push({name,passed:!!passed});
  const stable=x=>x&&typeof x==="object"?Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
  const equal=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  const norm=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob});
  const S=F.source,A=F.audit,plan=JSON.parse(F.dependency_plan),R=JSON.parse(F.predicate_registry);
  const old=JSON.parse(F.sixteen_plan),parent=JSON.parse(F.parent_plan),seven=JSON.parse(F.seven_plan);
  const target="P196.Direct196Overflow.BFifteenEightSixteenSixteenReturn";
  const namespace="Direct196Overflow.BFifteenEightSixteenSixteenReturn";
  const endpoints=["strengthen_same_fifteen_eight_family","previous_fifteen_eight_sixteen_sixteen","SevenFourteenSevenSixteenAt","FifteenEightSixteenSixteenAt"].map(n=>namespace+"."+n);
  const prints=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
  check("selected complete source identity",equal(norm(pin(S)),{bytes:7527,sha256:"cc825e6daffd05cd0a2763f1b604d5b25bffd3bc4f9bdfe6d2e9d9175efaa664",git_blob:"c12137399eab2568d8393e911618de26047e6349"}));
  check("selected complete audit identity",equal(norm(pin(A)),{bytes:25991,sha256:"116201bd07a17c009e470171854968ccef92536da9cb4d8b45de5bde9db402b4",git_blob:"fe7ebe0b623d29d6144706f788a7e386c01d5dd1"}));
  check("two public theorems two predicates four endpoints",([...S.matchAll(/^theorem /gm)]).length===2&&([...S.matchAll(/^def /gm)]).length===2&&equal(prints(S),endpoints)&&equal(prints(A),endpoints));
  check("full2 and two complete predicate signatures/body assertions",([...A.matchAll(/^#check /gm)]).length===4&&([...A.matchAll(/^example /gm)]).length===2&&([...A.matchAll(/:= rfl/g)]).length===2);
  const imports=[...S.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  check("exact three selected imports",equal(imports,["P196.Direct196Overflow.BFifteenEightFamilyReturn","P196.Direct196Overflow.BSixteenSevenZero","P196.Direct196Overflow.BSixteenSixteenReturn"])&&equal(imports,plan.imports));
  check("root-qualified supplier namespace bindings",S.includes("open _root_.Direct196Overflow.BFifteenEightFamilyReturn")&&S.includes("open _root_.Direct196Overflow.BSixteenSixteenReturn"));
  check("entire old predicates remain first conjuncts",R.SevenFourteenSevenSixteenAt.body.startsWith("SevenFourteenSevenEarlierAt t n d ∧ 5≤t ∧")&&R.FifteenEightSixteenSixteenAt.body.startsWith("FifteenEightFamilyEarlierAt t n a j d ∧ 6≤t ∧"));
  function body(s,n){const m=new RegExp("def "+n+"\\b").exec(s);if(!m)return null;const p=s.indexOf(":=",m.index)+2,e=s.indexOf("\n\n",p);return s.slice(p,e).trim();}
  for(const name of ["SevenFourteenSevenEarlierAt","FifteenEightFamilyEarlierAt"])
    check("literal accepted parent definition "+name,body(F.parent_source,name)===R[name].body);
  for(const name of ["SixteenSixteenEarlierAt","EightEightEarlierAt"])
    check("literal accepted1616 definition "+name,body(F.sixteen_source,name)===R[name].body);
  for(const name of ["SevenFourteenSevenSixteenAt","FifteenEightSixteenSixteenAt"])
    check("selected complete new definition "+name,body(S,name)===R[name].body);
  const tail=b=>b.slice(b.indexOf("    Canonical (orbit 196 (t-1)) r R"));
  const tail7=tail(R.SevenFourteenSevenEarlierAt.body),tail15=tail(R.FifteenEightFamilyEarlierAt.body);
  check("complete35-field seven-fourteen tuple retained literally",R.SevenFourteenSevenSixteenAt.body.includes("("+tail7.trimStart()+") ∧"));
  check("complete28-field fifteen-eight tuple retained literally",R.FifteenEightSixteenSixteenAt.body.includes("("+tail15.trimStart()+") ∧"));
  check("same source and bit used by1670 application",S.includes("(t-1) R u v r roomR ubit order canR source")&&(S.match(/\.actual_sixteen_seven_family_first_bit_one/g)||[]).length===1);
  check("same source and bit used by complete1616 application",S.includes("(t-1) R v r vbit roomR canR refined")&&(S.match(/\.previous_sixteen_sixteen_zero_or_nine/g)||[]).length===1);
  check("refined prefix changes only forced first bit",S.includes("simpa only [uOne,Nat.mul_one,Nat.reduceAdd] using source"));
  check("same outer parent row is extended",S.includes("strengthen_seven_fourteen_seven (t-1) R r older")&&S.includes("SevenFourteenSevenSixteenAt (t-1) R r"));
  check("old full parent preserved directly in both constructors",(S.match(/refine ⟨h, \?_⟩/g)||[]).length===2);
  check("no predecessor reselection or new scalar inversion",!/\bprevious_columns\b|\bnongrowing_inverse_unique\b|\bgrowing_output_bounds\b/.test(S));
  check("entry wrapper has original bits width and actual prefix only",S.includes("(d : Nat → Nat) (abit : a<2) (jbit : j<2)\n    (room : 5≤n) (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 3=[15,8+9*a,6+9*j])")&&S.includes("t n a j d abit jbit room can head"));
  check("unconditional clock strengthens through exact natural predecessors",S.includes("have olderClock : 4≤t-1 := incoming.2.2.2.2.1")&&S.includes("have olderClock : 5≤t-1 := extended.2.1")&&R.FifteenEightSixteenSixteenAt.body.includes("∧ 6≤t ∧"));
  check("width improvement is conditional on the same older v",S.includes("have highWidth : v=1 → 7≤n")&&S.includes("have wide : 6≤R := incoming.2.2.2.2.2.1 vOne")&&R.SevenFourteenSevenSixteenAt.body.endsWith("(v=1 → 7≤n)"));
  check("both inherited small-width clauses remain exact",S.includes("(R=5 → v=0 ∧ w=u ∧ columnSum r R 3=7+9*u)")&&S.includes("(R=6 → w=v ∧ columnSum r R 3=9*v)"));
  check("no admissions unsafe/native decision or new axioms",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(S.replace(/^#print axioms .*$/gm,"")));
  const e7=expandPredicates(R,"SevenFourteenSevenSixteenAt"),e15=expandPredicates(R,"FifteenEightSixteenSixteenAt");
  check("complete hygienic audit expansion matches selected bodies",A.includes("("+e7.body+") := rfl")&&A.includes("("+e15.body+") := rfl"));
  check("all six registered predicate names are fully expanded in audit RHS",Object.keys(R).every(n=>!new RegExp("\\b"+n+"\\b").test(e7.body+" "+e15.body)));
  check("expansion renames bound variables apart from parameters",Object.values(R).every(r=>r.bound.every(x=>!r.params.includes(x)))&&e7.trace.length===4&&e15.trace.length===8);
  check("exact129-provider130-node scope",plan.provider_count===129&&plan.p196_graph_nodes===130&&Object.keys(plan.providers).length===129&&Object.keys(plan.graph).length===130);
  check("all126 inherited provider records are unchanged",Object.entries(old.providers).every(([n,p])=>equal(p,plan.providers[n])));
  check("all97 parent providers are literal members of126 base",Object.keys(parent.providers).length===97&&Object.entries(parent.providers).every(([n,p])=>equal(p,old.providers[n])));
  check("all125 seven providers are literal members of126 base",Object.keys(seven.providers).length===125&&Object.entries(seven.providers).every(([n,p])=>equal(p,old.providers[n])));
  const seen=new Set(),visiting=new Set(),standard=new Set();let cycle=false,missing=false;
  function walk(n){if(["Lean","Std"].includes(n)){standard.add(n);return;}if(seen.has(n))return;if(visiting.has(n)){cycle=true;return;}if(!plan.graph[n]){missing=true;return;}visiting.add(n);plan.graph[n].forEach(walk);visiting.delete(n);seen.add(n);}
  walk(target);
  check("minimal complete acyclic graph and onlyLean/Std external roots",!cycle&&!missing&&seen.size===130&&equal([...standard].sort(),["Lean","Std"]));
  const order=new Map(plan.topological_order.map((n,i)=>[n,i]));
  check("selected provider topological order is exact and valid",order.size===129&&Object.keys(plan.providers).every(n=>order.has(n)&&plan.providers[n].imports.every(k=>["Lean","Std"].includes(k)||order.get(k)<order.get(n))));
  const actionNames=["strict-build","official-same-object-replay","imported-axiom-audit","full-type-audit"];
  let runtime=null;
  for(const name of ["parent","seven","sixteen"]){
    const outcome=JSON.parse(F[name+"_outcome"]),p=plan.providers[outcome.module];
    check(name+" actual four-gate acceptance",outcome.status==="SCOPED_RESEARCH_ACCEPTANCE"&&outcome.all_actions===4&&equal(outcome.actions.map(x=>x.name),actionNames)&&outcome.actions.every(x=>x.status==="passed"&&x.exit_code===0&&!x.wall_timeout&&x.cpu_limit_seconds===1200&&x.wall_limit_seconds===1200&&x.address_space_limit_bytes===8589934592&&x.LEAN_NUM_THREADS==="1"));
    check(name+" selected source audit object and outcome tuple",equal(norm(outcome.source),norm(pin(F[name+"_source"])))&&equal(norm(outcome.audit),norm(pin(F[name+"_audit"])))&&equal(outcome.source,p.source)&&equal(outcome.audit,p.audit)&&equal(outcome.object,p.object)&&equal(norm(p.outcome),norm(pin(F[name+"_outcome"]))));
    check(name+" exact imports and allowed axiom sets",equal([...F[name+"_source"].matchAll(/^import (\S+)$/gm)].map(m=>m[1]),outcome.imports)&&Object.values(outcome.axioms).every(a=>a.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
    if(runtime===null)runtime=outcome.runtime;else check(name+" same established runtime",equal(runtime,outcome.runtime));
  }
  for(const name of ["seven","sixteen"]){
    const outcome=JSON.parse(F[name+"_outcome"]),registry=JSON.parse(F[name+"_registry"]),record=registry[outcome.module];
    check(name+" actual registry matches outcome",equal(norm(record.source),norm(outcome.source))&&equal(norm(record.audit),norm(outcome.audit))&&equal(norm(record.object),norm(outcome.object))&&record.full_theorem_assertions===outcome.full_theorem_assertions&&record.definition_signatures===outcome.definition_signatures&&record.axiom_endpoint_count===outcome.axiom_endpoint_count&&equal(record.axioms,outcome.axioms)&&record.outcome===outcome.actions[0].log.replace(/strict-build\.log$/,"outcome.json"));
  }
  const failed=checks.filter(c=>!c.passed);
  return{schema:"p196.fifteen-eight-sixteen-sixteen.author-validation.v1",status:failed.length?"AUTHOR_FINDING":"AUTHOR_STATIC_PASS_SOURCE_ONLY_UNCOMPILED",author:"/root/lean_environment/retained169_scope_check",independent_review:false,module:target,source:norm(pin(S)),audit:norm(pin(A)),checks:{passed:checks.length-failed.length,failed:failed.length},records:checks,unresolved_findings:failed,providers:129,p196_nodes:130,full_theorems:2,predicate_signatures:2,predicate_body_assertions:2,axiom_endpoints:4,native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,transition_queries:0,new_global_claim:false,limitations:"Static author validation, exact supplier/graph joins and complete audit expansion only. No Lean elaboration, independent source-peer completion or native acceptance of this new module is claimed."};
}
const root=path.dirname(fileURLToPath(import.meta.url));
const manifest=JSON.parse(fs.readFileSync(path.join(root,"author_inputs.json"),"utf8"));
const F={};
for(const row of manifest.files){
  if(path.isAbsolute(row.relative_path)||row.relative_path.split("/").includes(".."))throw Error("invalid input path");
  const body=fs.readFileSync(path.join(root,row.relative_path),"utf8"),p=pin(body);
  if(p.bytes!==row.bytes||p.sha256!==row.sha256||p.blob!==row.git_blob)throw Error("input identity differs: "+row.name);
  F[row.name]=body;
}
const result=validate(F,pin,expandPredicates);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
process.exitCode=result.checks.failed?1:0;
