  const H = (function () { function utf8(s) {
  const out=[];
  for (const ch of s) {
    const c=ch.codePointAt(0);
    if(c<0x80)out.push(c);
    else if(c<0x800)out.push(0xc0|(c>>6),0x80|(c&63));
    else if(c<0x10000)out.push(0xe0|(c>>12),0x80|((c>>6)&63),0x80|(c&63));
    else out.push(0xf0|(c>>18),0x80|((c>>12)&63),0x80|((c>>6)&63),0x80|(c&63));
  }
  return out;
}
function sha256(s) {
  const data=utf8(s),n=data.length,bit=n*8;
  data.push(128);while(data.length%64!==56)data.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let j=3;j>=0;j--)data.push((high>>>(8*j))&255);
  for(let j=3;j>=0;j--)data.push((low>>>(8*j))&255);
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const ro=(x,n)=>(x>>>n)|(x<<(32-n));
  for(let off=0;off<data.length;off+=64){
    const w=new Array(64);
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<64;i++){
      const s0=ro(w[i-15],7)^ro(w[i-15],18)^(w[i-15]>>>3);
      const s1=ro(w[i-2],17)^ro(w[i-2],19)^(w[i-2]>>>10);
      w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;
    }
    let[a,b,c,d,e,f,g,h]=H;
    for(let i=0;i<64;i++){
      const s1=ro(e,6)^ro(e,11)^ro(e,25),ch=(e&f)^((~e)&g);
      const t1=(h+s1+ch+K[i]+w[i])>>>0;
      const s0=ro(a,2)^ro(a,13)^ro(a,22),maj=(a&b)^(a&c)^(b&c),t2=(s0+maj)>>>0;
      h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
    }
    [a,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)>>>0);
  }
  return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}
return {utf8,sha256}; })();
  function gitBlob(text) {
  const bytes=H.utf8(text),head=H.utf8("blob "+bytes.length+"\0"),data=[...head,...bytes];
  const bits=data.length*8;data.push(128);while(data.length%64!==56)data.push(0);
  const hi=Math.floor(bits/4294967296),lo=bits>>>0;
  for(const x of [hi,lo])for(let s=24;s>=0;s-=8)data.push((x>>>s)&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rot=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<data.length;off+=64){
    const w=new Array(80);
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])|0;
    for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      let f,k;
      if(i<20){f=(b&c)|((~b)&d);k=0x5a827999;}
      else if(i<40){f=b^c^d;k=0x6ed9eba1;}
      else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}
      else{f=b^c^d;k=0xca62c1d6;}
      const t=(rot(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rot(b,30);b=a;a=t;
    }
    h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;
  }
  return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}

"use strict";
function run(I,companionText){
 const checks=[],test=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=s=>s.replace(/\s+/g,"");
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(s),git_blob:gitBlob(s)});
 const M=JSON.parse(I.author_map_text),b={...I.bodies,[I.companion_path]:companionText};
 test("whole-author-map",same(pin(I.author_map_text),I.author_map_pin));
 for(const row of M.files){const text=b[row.relative_path],p=typeof text==="string"?pin(text):{};
  test("whole-payload:"+row.relative_path,["bytes","sha256","git_blob"].every(k=>p[k]===row[k]));}
 const S=b["source/BFiveTwelveTenTwelveNineReturn.lean.txt"],A=b["source/BFiveTwelveTenTwelveNineReturn.full1_predicate.audit.lean.txt"];
 const P=JSON.parse(b["dependency_plan.json"]),B=JSON.parse(b["inputs/small216/plan.json"]),C=JSON.parse(companionText),ps=C.provider_sources;
 const target=P.targets[0],parent=P.pending_providers["P196.Direct196Overflow.BTwoSixteenSmallThird"];
 const allSources={...ps,[parent.module]:b["inputs/small216/source.lean.txt"],[target.module]:S};
 test("source-target-pin",same(pin(S),target.source));test("audit-target-pin",same(pin(A),target.audit));
 test("full-public-header",S.includes(I.expected_theorem_header));
 test("one-public-theorem",(S.match(/^theorem /gm)||[]).length===1);
 test("one-public-predicate",(S.match(/^def /gm)||[]).length===1);
 test("two-source-axiom-queries",(S.match(/^#print axioms /gm)||[]).length===2);
 test("two-audit-axiom-queries",(A.match(/^#print axioms /gm)||[]).length===2);
 test("no-admission",!/^\s*(?:axiom |unsafe |.*\bsorry\b|.*\badmit\b)/m.test(S));
 test("no-native-evaluator",!S.includes("native_decide"));
 test("no-unavailable-by-contra",!S.includes("by_contra"));
 test("full-type-audit",A.includes("(room : 6≤L)")&&A.includes("(can : Canonical (orbit 196 t) d L)")&&A.includes("(head : wordPrefix (columnSum d L) 5=[5,12,10,12,9])")&&A.includes("t L d room can head"));
 const ds=S.indexOf(": Prop :=",S.indexOf("def FiveTwelveTenTwelveNineEarlierAt"))+": Prop :=".length;
 const de=S.indexOf("\ntheorem actual_five_twelve_ten_twelve_nine_growing_history",ds);
 const body=S.slice(ds,de).trim(),as=A.indexOf("=\n    (",A.indexOf("example (t L"))+"=\n    (".length,ae=A.indexOf(") := rfl",as);
 test("entire-expanded-predicate",body===A.slice(as,ae).trim()&&body===I.reviewed_predicate_body);
 test("all37-fields",I.reviewed_fields.length===37);
 for(const [i,f] of I.reviewed_fields.entries())test("literal-field:"+i,body.includes(f.term));
 test("constructor-order",compact(S).includes("exact⟨can,head,byomega,byomega,z,R,a,b,c,r,k,"+I.reviewed_fields.map(x=>x.proof).join(",")+"⟩"));
 test("one-actual-predecessor-selection",(S.match(/ZeroGapASecondActual\.previous_columns/g)||[]).length===1);
 test("same-canonical-pending-exclusion",S.includes("actual_two_sixteen_small_third_impossible\n          (t-1) R 4 z (by omega) (by decide) (by decide) canZ source3"));
 test("exact-own-clock-application",S.includes("actual_width_five_three (t-1) R z (by omega) canZ"));
 test("actual-fifth-terminal",body.includes("SevenColumn.carry (columnSum z R 4) (carry (columnSum z R) (R-5))=carry (columnSum z R) (R-4)"));
 test("scalar-fifth-terminal",body.includes("SevenColumn.carry (9*r) k=r"));
 test("true-k-definition",S.includes("let k := carry q (R-5)"));
 test("full-sixth-map",body.includes("columnSum d L 5=(columnSum z R 5+r)%10+(9*r+k)%10"));
 test("R9-conditional-only",body.endsWith("(R=9 → r=0 ∧ k=c)"));
 test("no-unrequested-late-bit-selection",!body.includes("b≤a")&&!body.includes("100≤t")&&!body.includes("101≤t"));
 test("low-five-carries",I.reviewed_fields.filter(x=>/^carry .* [1-5]=/.test(x.term)).length===5);
 test("far-five-carries",I.reviewed_fields.filter(x=>/^carry .*\(R-[1-5]\)=/.test(x.term)).length===5);
 test("five-actual-cuts",I.reviewed_fields.filter(x=>x.term.startsWith("actualState ")).length===5);
 const imports=s=>[...s.matchAll(/^import\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 test("target-exact-imports",same(imports(S),target.imports));
 test("parent-exact-imports",same(imports(allSources[parent.module]),parent.imports));
 test("parent-source-pin",["bytes","sha256","git_blob"].every(k=>pin(allSources[parent.module])[k]===parent.source[k]));
 test("parent-audit-pin",["bytes","sha256","git_blob"].every(k=>pin(b["inputs/small216/audit.lean.txt"])[k]===parent.audit[k]));
 test("pending-original-row-literal",same(parent.original_row,B.targets.find(x=>x.module===parent.module)));
 test("parent-remains-source-only",parent.status==="SOURCE_ONLY_UNCOMPILED");
 test("exact124-accepted",Object.keys(P.providers).length===124);
 for(const [m,row] of Object.entries(P.providers)){
   test("whole-inherited-row:"+m,same(row,B.providers[m]));
   test("whole-source-identity:"+m,["bytes","sha256","git_blob"].every(k=>pin(ps[m])[k]===row.source[k]));
   test("complete-import-list:"+m,same(imports(ps[m]),row.imports));
 }
 const visiting=new Set(),seen=new Set(),standard=new Set(),edges=[];
 function visit(m){if(!m.startsWith("P196.")){standard.add(m);return;}if(seen.has(m))return;if(visiting.has(m))throw Error("cycle:"+m);
   visiting.add(m);const row=P.providers[m]||P.pending_providers[m]||P.targets.find(x=>x.module===m);if(!row)throw Error("missing:"+m);
   for(const d of row.imports){if(d.startsWith("P196."))edges.push([m,d]);visit(d);}visiting.delete(m);seen.add(m);}
 visit(target.module);
 test("minimal126-nodes",seen.size===126&&Object.keys(P.providers).every(m=>seen.has(m)));
 test("exact195-project-edges",edges.length===195);
 test("topological-order",P.topological_order.length===126&&edges.every(([m,d])=>P.topological_order.indexOf(d)<P.topological_order.indexOf(m)));
 test("external-standard-roots",same([...standard].sort(),["Lean","Std"]));
 const apis=JSON.parse(b["checks/used_api_inventory.json"]).declarations;
 test("complete29-api-inventory",apis.length===29);
 for(const x of apis){
   test("whole-api-declaration:"+x.module+"."+x.name,allSources[x.module].includes(x.text)&&["bytes","sha256","git_blob"].every(k=>pin(x.text)[k]===x.declaration_pin[k]));
   test("api-source-binding:"+x.module+"."+x.name,["bytes","sha256","git_blob"].every(k=>pin(allSources[x.module])[k]===x.source[k]));
 }
 test("correct-private-module",S.includes("let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn"));
 test("correct-private-namespace",S.includes("let space := `Direct196Overflow.BTenEighteenZeroNineReturn"));
 test("official-private-name-construction",S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
 test("exact-four-private-aliases",same([...new Set([...S.matchAll(/reuse512Ten\[([A-Za-z0-9_]+)\]/g)].map(x=>x[1]))].sort(),["growing_emission","growing_next_cut","ng_cell","ng_old_inverse"].sort()));
 test("no-generic-proof-copy",!S.includes("private theorem ng_cell")&&!S.includes("private theorem growing_emission")&&!S.includes("private def NgCell"));
 const records=JSON.parse(b["inputs/original_B512_scalar_results.json"]).residual_fifth9_local.complete_profiles;
 test("existing16-complete-records",records.length===16);
 const carry=(x,z)=>Math.floor((x+z)/10),digit=(x,z)=>(x+z)%10;
 for(const [i,x] of records.entries()){
   const [a,b0,c,r]=x.far,k=x.terminal;
   test("retained-record:"+i,same(x.source,[14,7+9*a,3+9*b0,9+9*c,9*r])&&same(x.low,[1,a,b0,c,r])&&b0<=c&&r<=c&&r<=k&&carry(x.source[4],k)===r);
   test("original-physical-equations:"+i,
     1+digit(x.source[0],0)===5&&carry(x.source[0],a)===1&&
     [12,10,12,9].every((v,j)=>digit(x.source[j+1],x.low[j])+digit(x.source[j],x.far[j])===v)&&
     x.source.every((v,j)=>carry(v,j===4?k:x.far[j])===(j===0?1:x.far[j-1])));
 }
 test("all16-keys-distinct",new Set(records.map(x=>[...x.far,x.terminal].join(","))).size===16);
 test("no-prefix-only-fifth-ten-promoted",records.every(x=>x.source[4]===0||x.source[4]===9));
 test("official-repeat-prime-reference",I.official_tactic_reference.ref==="v4.19.0"&&I.official_tactic_reference.exact_declaration==="syntax (name := repeat') \"repeat' \" tacticSeq : tactic");
 test("no-new-profile-enumeration",I.new_profile_enumerations===0);
 test("no-native-provider-or-host-action",I.native_actions===0&&I.accepted_proof_replays===0&&I.object_reads===0&&I.provider_restorations===0&&I.host_actions===0&&I.ref_actions===0);
 return {schema:"p196.s51210129.independent-peer-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_NATIVE_PENDING":"FINDING",
 passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,
 counts:{accepted_providers:124,pending_suppliers:1,project_nodes:126,project_edges:195,full_theorems:1,predicate_bodies:1,predicate_fields:37,whole_apis:29,existing_terminal_profiles:16},
 independence:I.independence,qualification:"Whole source/API/mathematical-scope review plus independent text checks. Existing16 records were verified without generating new profiles. No Lean elaboration or native acceptance is claimed.",
 native_actions:0,accepted_proof_replays:0,new_profile_enumerations:0,object_reads:0,host_actions:0,ref_actions:0};
}
if(typeof module!=="undefined")module.exports=run;
if(typeof require!=="undefined"&&require.main===module){const fs=require("fs");const r=run(JSON.parse(fs.readFileSync(process.argv[2],"utf8")),fs.readFileSync(process.argv[3],"utf8"));process.stdout.write(JSON.stringify(r,null,2)+"\n");process.exitCode=r.failed?1:0;}
