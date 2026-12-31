function utf8(s){const a=[];for(const c of s){const p=c.codePointAt(0);if(p<128)a.push(p);else if(p<2048)a.push(192|(p>>>6),128|(p&63));else if(p<65536)a.push(224|(p>>>12),128|((p>>>6)&63),128|(p&63));else a.push(240|(p>>>18),128|((p>>>12)&63),128|((p>>>6)&63),128|(p&63));}return a;}
function padded(a){a=a.slice();const n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/536870912),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(8*i))&255);for(let i=3;i>=0;i--)a.push((lo>>>(8*i))&255);return a;}
const rotr=(x,n)=>(x>>>n)|(x<<(32-n));const rotl=(x,n)=>(x<<n)|(x>>>(32-n));const hex=a=>a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
function sha1(input){const a=padded(input),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let i=0;i<a.length;i+=64){const w=[];for(let j=0;j<16;j++)w[j]=(a[i+4*j]<<24)|(a[i+4*j+1]<<16)|(a[i+4*j+2]<<8)|a[i+4*j+3];for(let j=16;j<80;j++)w[j]=rotl(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let [A,B,C,D,E]=h;for(let j=0;j<80;j++){const f=j<20?(B&C)|(~B&D):j<40?B^C^D:j<60?(B&C)|(B&D)|(C&D):B^C^D;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rotl(A,5)+f+E+k+w[j])|0;E=D;D=C;C=rotl(B,30);B=A;A=t;}h[0]=(h[0]+A)|0;h[1]=(h[1]+B)|0;h[2]=(h[2]+C)|0;h[3]=(h[3]+D)|0;h[4]=(h[4]+E)|0;}return hex(h);}
function sha256(input){const a=padded(input),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];for(let i=0;i<a.length;i+=64){const w=[];for(let j=0;j<16;j++)w[j]=(a[i+4*j]<<24)|(a[i+4*j+1]<<16)|(a[i+4*j+2]<<8)|a[i+4*j+3];for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=((rotr(x,7)^rotr(x,18)^(x>>>3))+w[j-16]+(rotr(y,17)^rotr(y,19)^(y>>>10))+w[j-7])|0;}let [A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const t1=(H+(rotr(E,6)^rotr(E,11)^rotr(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0;const t2=((rotr(A,2)^rotr(A,13)^rotr(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let j=0;j<8;j++)h[j]=(h[j]+v[j])|0;}return hex(h);}
function pin(s){const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8("blob "+b.length+"\0").concat(b))};}
function hashSelfTest(){if(sha256(utf8(""))!=="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")throw Error("SHA256 empty");if(sha256(utf8("abc"))!=="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")throw Error("SHA256 abc");if(sha1(utf8("abc"))!=="a9993e364706816aba3e25717850c26c9cd0d89d")throw Error("SHA1 abc");if(pin("").git_blob!=="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391")throw Error("Git empty");}
function review6105(I) {
 hashSelfTest();
 const S=I.source,A=I.audit,P=JSON.parse(I.plan),P1=JSON.parse(I.plan13011),P2=JSON.parse(I.plan352);
 const checks=[],proofs={},inverses={},observations={};
 const check=(id,ok,detail={})=>checks.push({id,pass:!!ok,...detail});
 const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const idpin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const imp=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
 const count=(s,r)=>[...s.matchAll(r)].length;
 function block(s,k,n){const at=s.indexOf(k+" "+n);if(at<0)throw Error("missing "+k+" "+n);
   const tail=s.slice(at),m=/\n(?=(?:theorem |def |private theorem |private def |#print axioms |end ))/.exec(tail);
   return tail.slice(0,m?m.index:tail.length).trimEnd();}
 const rhs=b=>b.slice(b.indexOf(":=")+2).trim();
 const header=b=>b.slice(0,b.indexOf(":=")).trimEnd();
 const base="Direct196Overflow.BSixTenFiveFourthReturn.";
 for (const [key,expected] of Object.entries(I.expectedPins)) {
   const actual=pin(I[key]);check("pin:"+key,same(actual,idpin(expected)),{actual,expected:idpin(expected)});
 }
 for(const [key,git] of Object.entries(I.refIDs))check("reference_git:"+key,pin(I[key]).git_blob===git,{actual:pin(I[key]),git});
 check("source_imports",same(imp(S),P.target.imports),{actual:imp(S)});
 check("audit_import",same(imp(A),[P.target.module]));
 check("public_counts",count(S,/^theorem /gm)===4&&count(S,/^def /gm)===2);
 check("audit_counts",count(A,/^example /gm)===6&&count(A,/^#check /gm)===2&&count(A,/:= rfl/g)===2);
 check("source_no_helper_copies",!/^private (?:theorem|def) /m.test(S)&&!S.includes("mkPrivateNameCore"));
 check("source_no_selection",!S.includes("previous_columns"));
 check("source_no_admission_or_unsupported_tactic",!/\b(?:sorry|admit|unsafe|native_decide|by_contra)\b|^axiom /m.test(S));
 check("options",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 1000000"].every(x=>S.includes(x)&&A.includes(x)));
 const endpoints=[...P.target.theorem_endpoints,...P.target.definition_endpoints];
 check("source_axiom_prints",same([...S.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),endpoints));
 check("audit_axiom_prints",same([...A.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),endpoints));
 for(const full of P.target.theorem_endpoints) {
   const n=full.slice(base.length),b=block(S,"theorem",n),h=header(b);
   const body=h.slice(("theorem "+n).length).trim(),split=body.lastIndexOf(" :");
   const args=body.slice(0,split).replace(/\((history|room|can|head) :/g,"(_$1 :");
   const result=body.slice(split+2).trimStart();
   const asserted="example : ∀ "+args+",\n    "+result+" :=\n  "+full;
   proofs[n]={source_header:h,full_audit_assertion:asserted};
   check("full_type:"+n,A.includes(asserted),{header:h});
 }
 const defs=[["SixTenFiveFourthAt","SixTenFiveEarlierAt","\n    ) ∧ (carry"],["ThirteenZeroElevenFourthAt","ThirteenZeroElevenEarlierAt","\n    ) ∧ SixTenFiveFourthAt"]];
 for(const [n,old,ending] of defs) {
   const d=block(S,"def",n),body=rhs(d),oldBody=block(I.parent13011,"def",old).split(":=\n")[1];
   const assertion="example (t n : Nat) (d : Nat → Nat) :\n  "+base+n+" t n d =\n  ("+body+") := rfl";
   check("definition_rfl:"+n,A.includes(assertion));
   check("definition_arrow:"+n,A.includes("#check ("+base+n+" : Nat → Nat → (Nat → Nat) → Prop)"));
   const newBody=d.split(":=\n")[1],sep=newBody.indexOf("\n    (\n"),end=newBody.indexOf(ending);
   const oldSep=oldBody.indexOf("\n    Canonical");
   const oldPrefix=oldBody.slice(0,oldSep),newPrefix=newBody.slice(0,sep);
   const oldSelected=oldBody.slice(oldSep+1),newSelected=newBody.slice(sep+"\n    (\n".length,end);
   check("literal_prefix:"+n,oldPrefix===newPrefix);
   check("literal_selected_body:"+n,oldSelected===newSelected);
   const reconstructed=newPrefix+"\n"+newSelected;
   check("whole_parent_inverse:"+n,reconstructed===oldBody);
   inverses[n]={old_definition:old,old_prefix:oldPrefix,old_selected_body:oldSelected,selected_body:newSelected,new_append:newBody.slice(end+1),whole_old_rhs:oldBody,reconstructed_old_rhs:reconstructed,expanded_new_rhs:body};
 }
 for(const [now,old] of [["previous_six_ten_five_fourth","previous_six_ten_five"],["previous_thirteen_zero_eleven_fourth","previous_thirteen_zero_eleven"]]){
   const b=block(S,"theorem",now),ob=block(I.parent13011,"theorem",old),h=header(b),oh=header(ob);
   const args=x=>x.slice(x.indexOf("\n")).split(" :\n")[0];
   check("unchanged_entry:"+now,args(h)===args(oh));
   check("single_parent_call:"+now,count(b,new RegExp("\\b"+old+"\\b","g"))===1);
 }
 check("same_inner_witness",S.includes("refine ⟨can,head,wide,age,r,R,body,?_⟩"));
 check("same_outer_witness",S.includes("refine ⟨can,head,wide,age,r,R,c,body,?_⟩"));
 check("inner_on_supplied_row",S.includes("exact refine_six_ten_five_fourth (t-1) R r older"));
 check("bound_on_same_row",S.includes("(t-1) R (columnSum r R 3) r (by omega) canR source4"));
 check("typed_prefix_projections",[0,1,2].every(i=>S.includes("congrArg (fun xs : List Nat => xs.getD "+i+" 0) source")));
 check("ng_conditional",S.includes(") ∧ (carry (columnSum r R) R=0 →"));
 check("growing_corner_preserved",S.includes("(R=5 → b=1 ∧ f=a ∧ columnSum r R 3=4+9*a)"));
 check("neutral9_physical",S.includes("low4.trans l0,far4.trans c1,out"));
 check("ten_physical_far",S.includes("out.trans far4.symm"));
 check("no_new_global_false",!/^theorem[\s\S]*?: False/m.test(S));
 const bh=header(block(I.parent352,"theorem","actual_three_five_two_fourth_le_ten"));
 check("bound_full_api",bh==="theorem actual_three_five_two_fourth_le_ten\n    (t n B : Nat) (d : Nat → Nat) (room : 5≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[3,5,2,B]) : B≤10");
 const slice=I.extraProviders["P196.Actual196FourteenSourceNineReturnSlice01"];
 const publicPrefix=block(slice,"theorem","prefix_four");
 check("prefix_four_public",/^theorem prefix_four/.test(publicPrefix)&&!slice.includes("private theorem prefix_four"));
 check("prefix_four_namespace",slice.includes("namespace Actual196FourteenSourceNineReturnSlice")&&S.includes("open Actual196FourteenSourceNineReturnSlice (prefix_four)"));
 check("prefix_four_api",publicPrefix.replace(/\s/g,"").includes("wordPrefixq4=[q0,q1,q2,q3]"));

 const accepted=P.accepted_providers,pending=P.pending_parents;
 check("counts",Object.keys(accepted).length===130&&Object.keys(pending).length===2&&Object.keys(P.graph).length===133);
 check("parent13011_count",Object.keys(P1.providers).length===130);
 check("parent352_count",Object.keys(P2.providers).length===124);
 check("source_only_boundary",P.status==="SOURCE_ONLY_WITH_TWO_PENDING_PARENTS"&&Object.values(pending).every(x=>x.status==="SOURCE_ONLY_PARENT_NATIVE_PENDING_AT_FREEZE"));
 check("frozen_zero_actions",["native_actions","provider_replays","provider_restorations","provider_object_reads"].every(k=>P[k]===0));
 for(const name of ["runtime","allowed_axioms","limits"]){
   check("inherited_"+name+"_13011",same(P[name],P1[name]));
   check("inherited_"+name+"_352",same(P[name],P2[name]));
 }
 check("resource_limits",P.limits.seconds_per_action===1200&&P.limits.address_space_bytes===8589934592&&P.limits.threads===1);
 const reused=[],fresh=[];
 for(const [m,row] of Object.entries(accepted)){
   check("whole_original_record:"+m,same(row,P1.providers[m]));
   check("accepted_graph_edges:"+m,same(P.graph[m],row.imports));
   let observation;
   if(Object.hasOwn(I.extraProviders,m)){
     const text=I.extraProviders[m],actual=pin(text);
     observation={method:"fresh_whole_source_text",actual_source:actual,imports:imp(text),object_bytes_read:false};fresh.push(m);
   }else{
     const old=I.previousObservations[m];
     observation={...old,method:"reused_prior_whole_source_identity_and_import_observation",original_observation_record:I.previousObservationPin};reused.push(m);
   }
   observations[m]=observation;
   check("provider_source_identity:"+m,!!observation&&same(idpin(observation.actual_source),idpin(row.source)),{method:observation.method});
   check("provider_actual_imports:"+m,same(observation.imports,row.imports));
   check("provider_no_object_read:"+m,observation.object_bytes_read===false);
 }
 for(const [m,row] of Object.entries(P2.providers)){
   check("parent_overlap_source:"+m,!!accepted[m]&&same(idpin(row.source),idpin(accepted[m].source)));
   check("parent_overlap_object:"+m,!!accepted[m]&&same(idpin(row.object),idpin(accepted[m].object)));
 }
 check("observation_coverage",fresh.length===3&&reused.length===127);
 for(const [m,key,pk,ak] of [
  ["P196.Direct196Overflow.BThirteenZeroElevenReturn","parent13011",P1,"parent13011audit"],
  ["P196.Direct196Overflow.BThreeFiveTwoFourthBound","parent352",P2,"parent352audit"]]){
   const r=pending[m];
   check("pending_source_identity:"+m,same(pin(I[key]),idpin(r.source)));
   check("pending_audit_identity:"+m,same(pin(I[ak]),idpin(r.audit)));
   check("pending_actual_imports:"+m,same(imp(I[key]),r.imports));
   check("pending_graph_edges:"+m,same(P.graph[m],r.imports));
   check("pending_parent_target:"+m,same(r.source,pk.target.source)&&same(r.audit,pk.target.audit)&&same(r.imports,pk.target.imports));
 }
 check("target_graph_edges",same(P.graph[P.target.module],imp(S)));
 const nodes=new Set([...Object.keys(accepted),...Object.keys(pending),P.target.module]);
 check("graph_node_set",same([...nodes].sort(),Object.keys(P.graph).sort()));
 const standards=new Set();for(const [m,edges] of Object.entries(P.graph)){
   check("every_edge_resolves:"+m,edges.every(x=>nodes.has(x)||["Lean","Std"].includes(x)));
   for(const x of edges)if(!nodes.has(x))standards.add(x);
 }
 check("standard_terminals",same([...standards].sort(),["Lean","Std"])&&same(P.standard_imports,["Lean","Std"]));
 const seen=new Set(),active=new Set(),order=[];let cyclic=false;
 function visit(m){if(active.has(m)){cyclic=true;return;}if(seen.has(m)||!nodes.has(m))return;
   active.add(m);for(const d of P.graph[m])visit(d);active.delete(m);seen.add(m);order.push(m);}
 visit(P.target.module);
 check("graph_minimal_reachable",seen.size===133);
 check("graph_acyclic",!cyclic);
 check("topological_node_set",P.topological_order.length===133&&new Set(P.topological_order).size===133&&P.topological_order.every(x=>nodes.has(x)));
 const pos=Object.fromEntries(P.topological_order.map((m,i)=>[m,i]));
 check("topological_dependencies",Object.entries(P.graph).every(([m,ds])=>ds.every(d=>!nodes.has(d)||pos[d]<pos[m])));
 for(const r of P.references){
   const key=Object.keys(I.refIDs).find(k=>I.refIDs[k]===r.git_blob);
   if(key)check("parent_reference_full_pin:"+key,same(pin(I[key]),idpin(r)));
 }
 const evidence={source:pin(S),audit:pin(A),plan:pin(I.plan),public_types:proofs,predicate_inverses:inverses,public_prefix_four:publicPrefix,bound_full_header:bh,provider_observations:observations,provider_read_accounting:{fresh_source_texts:fresh,reused_prior_source_observations:reused,reuse_artifact:I.previousObservationPin,accepted_object_bytes_read:0,new_provider_proof_verifications:0},graph:{accepted:130,pending:2,total:133,standards:[...standards].sort(),minimal:true,topological_order:P.topological_order}};
 const failed=checks.filter(c=>!c.pass);
 return {status:failed.length?"SOURCE_REVIEW_CHECK_FINDINGS":"STATIC_CHECKS_PASS_NATIVE_PENDING",checks,passed:checks.length-failed.length,failed:failed.length,failures:failed,evidence};
}

if (typeof module !== "undefined") module.exports={review6105};
if (typeof require !== "undefined" && require.main===module) {
 const fs=require("node:fs"),path=require("node:path");
 const [manifestPath,blobDir,resultPath]=process.argv.slice(2);
 if(!manifestPath||!blobDir||!resultPath)throw Error("usage: node check_source.cjs input_manifest.json saved_blob_directory checks.json");
 const M=JSON.parse(fs.readFileSync(manifestPath,"utf8"));
 const read=p=>{const s=fs.readFileSync(path.join(blobDir,p.git_blob),"utf8"),a=pin(s);
 if(a.bytes!==p.bytes||a.sha256!==p.sha256||a.git_blob!==p.git_blob)throw Error("input identity "+p.git_blob);return s;};
 const input={};for(const [k,p]of Object.entries(M.references))input[k]=read(p);
 input.previousObservations=JSON.parse(input.previousObservations);
 input.extraProviders=Object.fromEntries(Object.entries(M.extraProviderSources).map(([m,p])=>[m,read(p)]));
 input.refIDs=M.refIDs;input.expectedPins=M.expectedPins;input.previousObservationPin=M.previousObservationPin;
 const result=review6105(input);fs.writeFileSync(resultPath,JSON.stringify(result,null,2)+"\n");
 process.stdout.write(JSON.stringify({status:result.status,passed:result.passed,failed:result.failed})+"\n");
 process.exitCode=result.failed?1:0;
}
