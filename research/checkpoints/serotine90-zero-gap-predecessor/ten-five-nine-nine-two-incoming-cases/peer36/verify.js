
function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}

function fixedPrefix(g,outputs) {
 let positions=0;
 let rows=[];
 for(let x=1;x<=18;x++)for(let h=0;h<=1;h++){
  positions++;
  if(Math.floor((x+h)/10)!==g)continue;
  const y=g===1?1+(x%10):(x%10)+((x+h)%10);
  if(y!==outputs[0])continue;
  rows.push({coefficients:[x],low:[0,Math.floor(x/10)],high:[g,h]});
 }
 const stages=[{column:0,output:outputs[0],rows:JSON.parse(JSON.stringify(rows))}];
 for(let i=1;i<outputs.length;i++){
  const next=[];
  for(const r of rows)for(let x=0;x<=18;x++)for(let h=0;h<=1;h++){
   positions++;
   const lo=r.low[i],hi=r.high[i];
   if(Math.floor((x+h)/10)!==hi)continue;
   const delayed=g===1?(r.coefficients[i-1]+hi)%10:(x+h)%10;
   if((x+lo)%10+delayed!==outputs[i])continue;
   next.push({coefficients:[...r.coefficients,x],low:[...r.low,Math.floor((x+lo)/10)],high:[...r.high,h]});
  }
  rows=next;
  stages.push({column:i,output:outputs[i],rows:JSON.parse(JSON.stringify(rows))});
 }
 return {clock:g,outputs,positions,stages,final:rows};
}

function verifyTenFiveNineNine(input, gitBlob) {
 const checks=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,value)=>{checks.push({name,passed:!!value});if(!value)throw Error(name);};
 const files=input.files, api=JSON.parse(files["API.json"]), types=JSON.parse(files["FULL_TYPES.json"]);
 check("all six complete source/API/type/audit identities",Object.entries(files).length===6&&Object.entries(files).every(([p,s])=>gitBlob(s)===input.identities[p]));
 check("full API and type endpoint records agree",same(api.endpoints,types.endpoints)&&same(api.supporting_predicate_definitions,types.supporting_predicate_definitions));
 check("full public scope is13/10/10 with33 total arguments",same(api.endpoints.map(e=>e.args.length),[13,10,10])&&api.explicit_argument_total===33);
 check("all six support definitions are nonempty named declarations",Object.entries(api.supporting_predicate_definitions).length===6&&Object.entries(api.supporting_predicate_definitions).every(([n,s])=>typeof s==="string"&&s.length>40&&s.startsWith("def "+n+" ")));
 check("support definitions occur literally in their full source",Object.entries(api.supporting_predicate_definitions).every(([n,s])=>(n==="CanonicalTwoIncoming"?files["numeric.lean"]:files["generic.lean"]).includes(s)));
 for(const e of api.endpoints){
   const source=files[e.file+".lean"], audit=files[e.file+"-audit.lean"];
   check("exact full public source boundary "+e.name,source.split(e.source_boundary).length===2);
   const example=e.header.replace("theorem "+e.name,"example")+" := by";
   check("exact unspecialized imported statement "+e.name,audit.split(example).length===2&&audit.includes("exact "+e.fully_qualified+" "+e.args.join(" ")));
 }
 check("six complete creations and inverse byte identities",input.inverse.files.length===6&&input.inverse.files.every(f=>f.before===""&&f.after===files[f.path]&&f.before_git_blob===gitBlob("")&&f.after_git_blob===gitBlob(files[f.path])));
 check("selected parent generic and numeric identities",gitBlob(input.parent_generic)==="f5f4ac6c47c91065497dd425752357314e399c41"&&gitBlob(input.parent_numeric)==="c8a134c5df7edfaabdff0fee1f19da5234481f80");
 check("four full private scalar helpers are byte-exact",input.common_helpers.startsWith("private theorem actual_column_bounds")&&input.parent_generic.includes(input.common_helpers)&&files["generic.lean"].includes(input.common_helpers)&&(input.common_helpers.match(/private theorem /g)||[]).length===4);
 check("canonical SAME-target helper is byte-exact",input.canonical_helper.startsWith("private theorem canonical_step_pair_predecessor")&&input.parent_numeric.includes(input.canonical_helper.trim())&&files["numeric.lean"].includes(input.canonical_helper));
 check("existing verified public restrictions are reused",files["generic.lean"].includes("growing_outer_ten_eight_prefix_restriction\n      q L hq hL hG h0 (Or.inl h1) (Or.inr h2) (Or.inl h3)")&&files["generic.lean"].includes("growing_five_two_impossible\n          b B hb (by omega) hbG hb0out hb1out"));
 check("generic retains two admissibilities and complete supplied join",api.endpoints[0].header.includes("(hb : Admissible B b) (ha : Admissible A a)")&&api.endpoints[0].header.includes("(hba : ∀ i, i < A → nextColumns b B i = a i)")&&api.endpoints[0].header.includes("(hW : 4 ≤ nextWidth a A)"));
 check("no caller clock or stronger width premise",!api.endpoints[0].header.includes("carry ")&&!api.endpoints[0].header.includes("4 ≤ A")&&!api.endpoints[0].header.includes("4 ≤ B"));
 check("growing source width-three boundary is retained",files["generic.lean"].includes("growing_width_three_mirror q L hL3 hG")&&files["generic.lean"].includes("(h0 : nextColumns q L 0 = 10) (h1 : nextColumns q L 1 = 5)"));
 check("both nearest clocks and third14 alternative are retained",api.supporting_predicate_definitions.TwoIncomingCases.includes("(carry a A = 1 ∧ GrowingProfile a A) ∨")&&api.supporting_predicate_definitions.NongrowingProfile.includes("(q 2 = 14 ∧ carry q 3 = 1 ∧ q 3 = 14"));
 check("last growing reflected cut is free",!api.supporting_predicate_definitions.GrowingProfile.includes("L-4"));
 check("numeric witnesses retain original target and both complete joins",api.supporting_predicate_definitions.CanonicalTwoIncoming.includes("∃ a A b B,")&&api.supporting_predicate_definitions.CanonicalTwoIncoming.includes("Canonical (orbit n 1) a A ∧ Canonical n b B")&&(api.supporting_predicate_definitions.CanonicalTwoIncoming.match(/∀ i,/g)||[]).length===2);
 check("actual age2 and SAME target d/L remain explicit",api.endpoints[2].header.includes("(hk : 2 ≤ k)")&&api.endpoints[2].header.includes("(hd : Canonical (orbit 196 k) d L)")&&files["numeric.lean"].includes("LychrelCertificates.orbit_add 196 (k-2) 2"));
 check("no admission custom axiom unsafe or native shortcut",Object.entries(files).filter(([p])=>p.endsWith(".lean")).every(([,s])=>!/(?:\bsorry\b|\badmit\b|^axiom\s|\bunsafe\b|\bnative_decide\b)/m.test(s)));
 const cells=(function predecessorCells(target, clock) {
  let states = [{q:[], low:[0], high:[clock]}], examined=0;
  for(let i=0;i<target.length;i++){
    const next=[];
    for(const state of states)for(let q=(i===0?1:0);q<=18;q++)for(let high=0;high<=1;high++){
      examined++;
      const low=state.low[i], highPrevious=state.high[i];
      if(Math.floor((q+high)/10)!==highPrevious)continue;
      const emission=clock===0?((q+low)%10+(q+high)%10):(i===0?q%10+1:(q+low)%10+(state.q[i-1]+highPrevious)%10);
      if(emission!==target[i])continue;
      next.push({q:state.q.concat(q),low:state.low.concat(Math.floor((q+low)/10)),high:state.high.concat(high)});
    }
    states=next;
  }
  return {target,clock,examined,states};
});
 const ng=cells([10,5,9,9],0),g=cells([10,5,9,9],1);
 const second=[[5,2,9,9],[5,2,9,14],[5,2,14,14]].map(t=>cells(t,0));
 const queries=[ng,g,...second];
 check("all five stored bounded relations reproduce exactly",same(queries,input.primary_queries));
 check("fixed primary calculation is1016 positions",queries.reduce((n,r)=>n+r.examined,0)===1016);
 check("nongrowing first retains exactly three coefficient alternatives",same(ng.states.map(s=>s.q),[[5,2,9,9],[5,2,9,14],[5,2,14,14]]));
 const isNG=s=>{const q=s.q,l=s.low,h=s.high;return q[0]===5&&q[1]===2&&l[1]===0&&l[2]===0&&h[1]===0&&h[2]===1&&h[3]===1&&((q[2]===9&&l[3]===0&&h[4]===1&&((q[3]===9&&l[4]===0)||(q[3]===14&&l[4]===1)))||(q[2]===14&&l[3]===1&&q[3]===14&&l[4]===1&&h[4]===0));};
 check("every nongrowing first carry profile matches",ng.states.every(isNG));
 const isG=s=>{const q=s.q,l=s.low,h=s.high;return q[0]===9&&q[1]===15&&l[1]===0&&l[2]===1&&h[1]===1&&((q[2]===3&&l[3]===0&&h[2]===0)||(q[2]===12&&l[3]===1&&h[2]===1))&&((q[3]===6&&l[4]===0&&h[3]===0)||(q[3]===15&&l[4]===1&&h[3]===1));};
 check("all eight growing first profiles match",g.states.length===8&&g.states.every(isG));
 check("both final reflected cuts survive each growing local prefix",[[9,15,3,6],[9,15,3,15],[9,15,12,6],[9,15,12,15]].every(q=>same(g.states.filter(s=>same(s.q,q)).map(s=>s.high[4]),[0,1])));
 const expected=[
 [[9,9,4,4,0,0,0,1],[9,9,9,4,1,0,0,0],[9,9,9,9,1,1,0,0]],
 [[9,14,4,7,0,0,0,0],[9,14,9,6,1,0,0,1]],
 [[14,14,6,17,0,1,1,0]]
 ];
 const actual=second.map(r=>r.states.map(s=>[r.target[2],r.target[3],s.q[2],s.q[3],s.low[3],s.low[4],s.high[3],s.high[4]]));
 check("all six correlated second tails match the SAME nearest row",same(actual,expected));
 check("second common coefficients and all shared carries match",second.flatMap(r=>r.states).every(s=>s.q[0]===2&&s.q[1]===11&&s.low[1]===0&&s.low[2]===1&&s.high[1]===1&&s.high[2]===0));
 check("primary verification is separate from preliminary deeper exploration",input.primary_queries.length===5&&input.qualifications.exploratory_queries===30&&input.qualifications.exploratory_Lean_status==="NOT_FORMALIZED_OR_ACCEPTED");
 return {schema:"p196-ten-five-nine-nine-author-verification-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",passed:checks.length,failed:0,checks,primary_queries:5,primary_positions:1016,full_argument_counts:[13,10,10],native_executions:0};
}


function declaration10599(src,name){
 const p=src.indexOf("theorem "+name+"\n");if(p<0)throw Error("Missing "+name);
 const start=src.lastIndexOf("\n",p)+1;
 const rest=src.slice(p+name.length+8),m=/\n(?:(?:private )?theorem |#print axioms |end )/.exec(rest);
 return src.slice(start,m?p+name.length+8+m.index:src.length).trimEnd();
}
function binders10599(header){
 const names=[];let i=header.indexOf("\n")+1;
 while(i<header.length){
  while(/\s/.test(header[i]||""))i++;if(header[i]!=="(")break;
  let d=1,j=i+1;while(j<header.length&&d){if(header[j]==="(")d++;if(header[j]===")")d--;j++;}
  names.push(...header.slice(i+1,j-1).split(":")[0].trim().split(/\s+/));i=j;
 }return names;
}
function literalPredicate10599(definition,rows){
 let s=definition.slice(definition.indexOf(":=")+2).trim();
 s=s.replace(/carry ([a-z]) \(([A-Z])-([1-4])\)/g,(_,r,L,i)=>String(rows[r].high[+i]));
 s=s.replace(/carry ([a-z]) ([0-4])/g,(_,r,i)=>String(rows[r].low[+i]));
 s=s.replace(/\b([a-z]) ([0-3])\b/g,(_,r,i)=>String(rows[r].q[+i]));
 s=s.replace(/\b[LAB]\b/g,"20").replace(/≤/g,"<=").replace(/∧/g,"&&").replace(/∨/g,"||").replace(/(?<!<)=/g,"===");
 if(/[^\d\s()&|<=>]/.test(s))throw Error("Nonliteral predicate "+s);
 return (0,eval)(s);
}


function review10599(I,X){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,pass:true});};
 const F=I.files,S=F["generic.lean"],N=F["numeric.lean"],A=JSON.parse(F["API.json"]),D=JSON.parse(X.bounded),defs=A.supporting_predicate_definitions;
 ck("author33 reproduces exactly",eq(verifyTenFiveNineNine(I,gitBlob),JSON.parse(X.author)));
 ck("all supplemental immutable identities match",Object.entries(X.pins).every(([k,v])=>gitBlob(X[k])===v));
 ck("all explicit binder names are independently extracted",A.endpoints.every(e=>eq(binders10599(e.header),e.args)&&e.args.length===e.explicit_arguments));
 ck("source and imported complete boundaries match independently",A.endpoints.every(e=>F[e.file+".lean"].split(e.header+" := by").length-1===1&&F[e.file+"-audit.lean"].split(e.header.replace(/^theorem\s+\w+/,"example")+" := by").length-1===1));
 ck("numeric audit opens both profile namespaces",F["numeric-audit.lean"].includes("open "+A.modules.generic.module+"\n")&&F["numeric-audit.lean"].includes("open "+A.modules.numeric.module+"\n"));
 ck("six support definitions are nonempty complete source declarations",Object.keys(defs).length===6&&Object.entries(defs).every(([n,t])=>t.length>40&&t.startsWith("def "+n+" ")&&(n==="CanonicalTwoIncoming"?N:S).split(t).length-1===1));
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 ck("direct imports are exact",eq(imports(S),A.modules.generic.direct_imports.map(r=>r.module))&&eq(imports(N),[A.modules.generic.module]));
 ck("old recursive closure is exactly the two restrictions plus Foundation",A.modules.generic.direct_imports.every(r=>gitBlob(X.dependencies[r.module])===r.source_git_blob&&eq(imports(X.dependencies[r.module]),["P196.Foundations.LychrelDigitSums"])));
 ck("no pending donor-module import was introduced",!imports(S).includes("P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenNineNineIncomingReturn"));
 const names=["actual_column_bounds","actual_nongrowing_cell","growing_successor_emission","growing_width_three_mirror"];
 ck("four full helper declarations are independently byte-compared",names.every(n=>declaration10599(S,n)===declaration10599(I.parent_generic,n)));
 ck("canonical transport declaration is independently byte-compared",declaration10599(N,"canonical_step_pair_predecessor")===declaration10599(I.parent_numeric,"canonical_step_pair_predecessor"));
 ck("all generic premise names retain the SAME full edge",eq(A.endpoints[0].args,["b","a","B","A","hb","ha","hBA","hba","hW","h0","h1","h2","h3"]));
 ck("growing arm leaves the previous row clock unspecified",defs.TwoIncomingCases.includes("(carry a A = 1 ∧ GrowingProfile a A) ∨")&&defs.TwoIncomingCases.indexOf("carry b B")>defs.TwoIncomingCases.indexOf("∨"));
 ck("nongrowing arm retains previous NG and B=A",defs.TwoIncomingCases.includes("carry a A = 0 ∧ carry b B = 0 ∧ B = A"));
 ck("source width three is handled by actual successor symmetry",S.includes("have hWL : 4 ≤ L+1")&&S.includes("by_cases hlarge : 4 ≤ L")&&S.includes("growing_width_three_mirror q L hL3 hG"));
 ck("existing growing profiles use the full exact disjunction arguments",S.includes("q L hq hL hG h0 (Or.inl h1) (Or.inr h2) (Or.inl h3)")&&S.includes("b B hb (by omega) hbG hb0out hb1out"));
 const Q=D.formalized_scope_queries.map(r=>{const t=fixedPrefix(r.clock,r.target);return{target:r.target,clock:r.clock,examined:t.positions,states:t.final.map(s=>({q:s.coefficients,low:s.low,high:s.high}))};});
 ck("all five primary relations independently reproduce exactly",Q.length===5&&eq(Q,D.formalized_scope_queries));
 ck("only1016 primary positions are recomputed",Q.reduce((n,r)=>n+r.examined,0)===1016);
 ck("nearest NG keeps all three actual prefixes",eq(Q[0].states.map(r=>r.q),[[5,2,9,9],[5,2,9,14],[5,2,14,14]]));
 ck("source NG predicate literally matches each exact state",Q[0].states.every(q=>literalPredicate10599(defs.NongrowingProfile,{q})));
 ck("source G predicate literally matches all eight exact states",Q[1].states.length===8&&Q[1].states.every(q=>literalPredicate10599(defs.GrowingProfile,{q})));
 ck("final growing reflected cut remains unfixed",!defs.GrowingProfile.includes("L-4")&&eq([...new Set(Q[1].states.map(s=>s.high[4]))].sort(),[0,1]));
 const pairs=Q.slice(2).flatMap(r=>r.states.map(b=>({a:Q[0].states.find(a=>eq(a.q,r.target)),b})));
 const tail=defs.SecondTail.slice(defs.SecondTail.indexOf(":=")+2).trim(),clauses=tail.slice(1,-1).split(/\)\s*∨\s*\(/);
 const matrix=pairs.map(p=>clauses.map(c=>literalPredicate10599("x := "+c,{a:p.a,b:p.b})));
 ck("six literal tail clauses preserve every correlated coefficient and cut",pairs.length===6&&clauses.length===6&&matrix.every((r,i)=>r.every((v,j)=>v===(i===j))));
 ck("common second-row definition agrees with all six states",pairs.every(p=>literalPredicate10599(defs.SecondProfile.replace("SecondTail b a B","("+tail+")"),{a:p.a,b:p.b})));
 ck("third14 nearest branch remains explicitly represented",defs.NongrowingProfile.includes("q 2 = 14")&&defs.SecondTail.includes("a 2 = 14 ∧ a 3 = 14 ∧ b 2 = 6 ∧ b 3 = 17"));
 ck("exploratory30 records remain distinct and are not recomputed",D.further_exploration_only.length===30&&D.further_exploration_only.reduce((n,r)=>n+r.examined,0)===9516&&D.qualification.includes("no theorem or global exclusion status"));
 const positive=D.further_exploration_only.find(r=>r.clock===1&&eq(r.target,[1,5,13,8]));
 ck("saved positive exploratory return is not discarded",positive&&eq(positive.states.map(r=>r.q),[[10,4,18,9],[10,13,18,9]]));
 ck("growing fourth calculation retains actual transition and reflected cut",S.includes("growing_successor_emission q L 2 hq (by omega) hG")&&S.includes("rw [ix3] at hh4 ht3")&&S.includes("have hh3 := carry_bounded q L hq.2.2.1 (L-3)"));
 ck("numeric proof uses exactly two genuine predecessor calls",N.split("    canonical_step_pair_predecessor ").length-1===2&&N.includes("canonical_step_pair_predecessor (orbit n 1) d L")&&N.includes("canonical_step_pair_predecessor n a A hn ha"));
 ck("numeric output retains all four witnesses and nine facts",N.includes("exact ⟨a, A, b, B, ha, hb, haAdm, hbAdm, hAL, hda, hBA, hba, hcases⟩"));
 ck("all four supplied target column orientations remain exact",[0,1,2,3].every(i=>N.includes("((hda "+i+" (by omega)).symm.trans h"+i+")")));
 ck("actual k>=2 and the original d,L are preserved",A.endpoints[2].header.includes("(hk : 2 ≤ k)")&&A.endpoints[2].header.includes("(hd : Canonical (orbit 196 k) d L)")&&N.includes("(LychrelCertificates.orbit_add 196 (k-2) 2).symm"));
 const opts=s=>[...s.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]);
 ck("no option or resource increase against ordinary donors",eq(opts(S),opts(I.parent_generic))&&eq(opts(N),opts(I.parent_numeric)));
 ck("no unsafe axiom admission or elaborator shortcut",!/^(?:unsafe\s+|axiom\s+|elab\s+|initialize\s+|opaque\s+)/m.test(S+"\n"+N)&&!/\b(?:sorry|admit|native_decide|run_tac|by_contra)\b/.test(S+"\n"+N));
 ck("the new pair remains native pending and makes no occurrence claim",A.native===null&&A.status==="SOURCE_ONLY_NATIVE_PENDING"&&A.mathematical_scope.no_occurrence_or_exclusion_claim===true);
 const index=JSON.parse(X.index);
 ck("complete author index selects the six exact reviewed artifact bodies",Object.entries({"generic.lean":"generic","numeric.lean":"numeric","generic-audit.lean":"generic_audit","numeric-audit.lean":"numeric_audit","FULL_TYPES.json":"full_types","API.json":"api"}).every(([path,key])=>I.identities[path]===index.files[key]));
 const bodies=[...S.matchAll(/^(?:private )?theorem (\w+)\n/gm)].map(r=>({name:r[1],git_blob:gitBlob(declaration10599(S,r[1]))}));
 return{schema:"p196-10599-independent-source-mechanical-v1",status:"INDEPENDENT_SOURCE_PASS_NATIVE_PENDING",check_count:checks.length,checks,primary_queries:Q,primary_positions:1016,second_tail_literal_matrix:matrix,generic_proof_bodies:bodies,full_public_types:A.endpoints,exploration:{saved_queries:30,saved_positions:9516,recomputed:false},limitations:{Lean:false,Python:false,native:false,graph_or_census:false,provider:false,refs:false}};
}
