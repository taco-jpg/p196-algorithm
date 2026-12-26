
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

function verifyIndependent101499(authorInput, supplement) {
  const checks=[]; const check=(name,ok,detail=null)=>{if(!ok)throw Error(name);checks.push({name,pass:true,detail});};
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const api=JSON.parse(authorInput.api),types=JSON.parse(authorInput.types),inv=JSON.parse(authorInput.inverse),idx=JSON.parse(supplement.index),author=JSON.parse(supplement.author);
  const S=authorInput.generic,N=authorInput.numeric;
  function header(src,name){const i=src.indexOf("theorem "+name+"\n");if(i<0)throw Error(name);const j=src.indexOf(" := by",i);return src.slice(i,j);}
  function binders(h){let p=h.indexOf("\n")+1;const out=[];while(p<h.length){while(/\s/.test(h[p]||""))p++;if(h[p]!=="(")break;let d=1,q=p+1;while(d&&q<h.length){if(h[q]==="(")d++;if(h[q]===")")d--;q++;}const b=h.slice(p+1,q-1),c=b.indexOf(":");if(c<0)throw Error("binder");out.push(...b.slice(0,c).trim().split(/\s+/));p=q;}return out;}
  function decl(src,name){const re=new RegExp("^(?:private )?theorem "+name+"\\n","m"),m=re.exec(src);if(!m)throw Error(name);const start=m.index,rest=src.slice(start);const n=rest.slice(1).search(/\n(?:private theorem|\/--|theorem|#print)/);return (n<0?rest:rest.slice(0,n+1)).trimEnd();}
  const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  check("selected six artifact identities match authenticated bodies",Object.entries(authorInput.pins).every(([name,pin])=>gitBlob(authorInput[name])===pin));
  check("index selects exact source/audit/API/type bodies",idx.files.generic===gitBlob(S)&&idx.files.numeric===gitBlob(N)&&idx.files.generic_audit===gitBlob(authorInput.genericAudit)&&idx.files.numeric_audit===gitBlob(authorInput.numericAudit)&&idx.files.API===gitBlob(authorInput.api)&&idx.files.full_types===gitBlob(authorInput.types));
  check("full API and type record agree structurally",equal(api.endpoints,types.endpoints)&&equal(api.supporting_predicate_definitions,types.supporting_predicate_definitions));
  check("exact 23/10/10 unspecialized public argument counts",equal(api.endpoints.map(e=>binders(e.header).length),[23,10,10])&&api.endpoints.every(e=>equal(binders(e.header),e.args)));
  check("source header boundaries are exact and unique",api.endpoints.every(e=>header(authorInput[e.file],e.name)===e.header&&authorInput[e.file].split(e.header+" := by").length-1===1));
  check("full imported example boundaries and all explicit calls match",api.endpoints.every(e=>{const a=authorInput[e.file+"Audit"],h=e.header.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");return a.split(h+" := by").length-1===1&&a.includes("exact "+e.fully_qualified+" "+e.args.join(" "));}));
  check("numeric audit opens both exact namespaces",authorInput.numericAudit.includes("open "+api.modules.generic.module)&&authorInput.numericAudit.includes("open "+api.modules.numeric.module));
  check("source selected print names and audit counts remain one plus two",[...S.matchAll(/^#print axioms /gm)].length===1&&[...N.matchAll(/^#print axioms /gm)].length===2&&api.endpoints.every(e=>authorInput[e.file+"Audit"].includes("#print axioms "+e.fully_qualified)));
  check("full generic caller retains four admissibilities and three full joins",equal(api.endpoints[0].args,["v","c","b","a","V","C","B","A","hv","hc","hb","ha","hVC","hvc","hCB","hcb","hBA","hba","hW","h0","h1","h2","h3"]));
  check("sole generic lower-bound premise is target width four",api.endpoints[0].header.includes("(hW : 4 ≤ nextWidth a A)")&&!api.endpoints[0].header.includes("(hB :")&&!api.endpoints[0].header.includes("(hV :"));
  check("no generic caller clock or ancestor-existence premise",!api.endpoints[0].args.some(n=>/NG|G$/.test(n))&&!api.endpoints[0].header.includes("∃"));
  check("necessary two-nearest-row conclusion is not global exclusion",api.endpoints[0].header.endsWith("FourIncomingReturn b a B A")&&api.supporting_predicate_definitions.FourIncomingReturn.includes("carry a A = 0 ∧ carry b B = 1 ∧ B+1 = A"));
  check("oldest two clocks are not asserted",!api.supporting_predicate_definitions.FourIncomingReturn.includes("carry c")&&!api.supporting_predicate_definitions.FourIncomingReturn.includes("carry v"));
  check("direct and recursive import closure is exact",equal(imports(S),["P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes"])&&equal(imports(N),[api.modules.generic.module])&&equal(imports(supplement.dependency),["P196.Foundations.LychrelDigitSums"]));
  check("actual existing endpoint type and first projection justify growth rejection",supplement.dependency.includes("theorem growing_outer_ten_eight_prefix_restriction")&&supplement.dependency.includes("nextColumns v V 1 = 5 ∧ nextColumns v V 2 = 9")&&S.includes("q L hq hL hG h0 (Or.inr h1) (Or.inr h2) (Or.inl h3)")&&S.includes("have hfirst := h.1"));
  const reused=["actual_column_bounds","actual_nongrowing_cell","growing_successor_emission","growing_width_three_mirror","growing_two_thirteen_impossible"];
  check("five prior private helper declarations are byte-exact",gitBlob(authorInput.priorGeneric)==="fb75784059d72c897640f4bf3896675f1a927936"&&reused.every(n=>decl(S,n)===decl(authorInput.priorGeneric,n)));
  check("canonical transport helper is byte-exact",gitBlob(authorInput.priorNumeric)==="c3fb7d5f805b259448fdc167639882bbd6c9c751"&&decl(N,"canonical_step_pair_predecessor")===decl(authorInput.priorNumeric,"canonical_step_pair_predecessor"));
  const creation=[];
  for(const f of inv.files){if(f.before!==null||gitBlob(f.after_text)!==f.after_git_blob)throw Error("creation");let forward=""+f.after_text;if(gitBlob(forward)!==f.after_git_blob)throw Error("forward");let reverse=forward.slice(f.after_text.length);if(reverse!=="")throw Error("inverse");creation.push({path:f.path,after:f.after_git_blob,bytes:utf8(forward).length,complete_forward:true,complete_inverse:true});}
  check("six whole-file creations and inverses exact",creation.length===6&&Object.values(authorInput.pins).every(p=>creation.some(r=>r.after===p)));
  const delta=supplement.selected_delta,old=inv.earlier_source_variant.text;
  check("historical by_contra source authenticated",gitBlob(old)===inv.earlier_source_variant.git_blob&&inv.earlier_source_variant.git_blob==="7603b91112e4d82513129dd191308015102d80c1");
  check("selected width-case change is reversible and complete",old.slice(0,delta.position)+delta.new+old.slice(delta.position+delta.old.length)===S&&S.slice(0,delta.position)+delta.old+S.slice(delta.position+delta.new.length)===old);
  check("selected width-case change preserves full public type",header(old,api.endpoints[0].name)===header(S,api.endpoints[0].name)&&!S.includes("by_contra")&&S.includes("by_cases hlarge : 4 ≤ B"));
  const independent=author.queries.map(q=>{const r=fixedPrefix(q.clock,q.target);return {target:q.target,clock:q.clock,positions:r.positions,rows:r.final.map(x=>({q:x.coefficients,low:x.low,high:x.high}))};});
  check("all fifteen bounded scalar queries independently reproduce",independent.length===15&&independent.every((r,i)=>r.positions===author.queries[i].examined&&equal(r.rows,author.queries[i].states)));
  check("bounded total is 3124 positions over at most four columns",independent.reduce((n,r)=>n+r.positions,0)===3124&&independent.every(r=>r.target.length<=4));
  const find=(t,c)=>{const r=independent.find(r=>equal(r.target,t)&&r.clock===c);if(!r)throw Error("missing fixed query");return r.rows;};
  check("first NG row retains both 9/14 and complete exact cuts",equal(find([10,14,9,9],0),[{q:[5,7,4,9],low:[0,0,0,0,0],high:[0,0,0,1,1]},{q:[5,7,4,14],low:[0,0,0,0,1],high:[0,0,0,1,1]}]));
  check("first growing local relation is empty",find([10,14,9,9],1).length===0);
  check("second NG profiles retain correct fourth coefficients",equal(find([5,7,4,9],0).map(r=>r.q),[[2,13,11,14]])&&equal(find([5,7,4,14],0).map(r=>r.q),[[2,13,11,16]]));
  check("third NG profiles retain 16/17",equal(find([2,13,11,14],0).map(r=>r.q),[[1,6,15,16]])&&equal(find([2,13,11,16],0).map(r=>r.q),[[1,6,15,17]]));
  check("third growing clock excluded for both full profiles",find([2,13,11,14],1).length===0&&find([2,13,11,16],1).length===0);
  check("three-column positive local countercase retained",equal(find([1,6,15],1),[{q:[10,5,9],low:[0,1,0,0],high:[1,0,1,1]}]));
  check("fourth 16/17 targets empty under both clocks",[16,17].every(y=>[0,1].every(c=>find([1,6,15,y],c).length===0)));
  check("large-fourth proof explicitly keeps fourth premise",decl(S,"growing_one_six_fifteen_large_fourth_impossible").includes("(h3 : 16 ≤ nextColumns q L 3)")&&decl(S,"fourth_all_clock_impossible").includes("nextColumns q L 3 = 16 ∨ nextColumns q L 3 = 17"));
  check("large-fourth proof uses actual reflected third cut and delayed ninth coefficient",S.includes("have hq2 : q 2 = 9 := by omega")&&S.includes("have hh3eq : carry q (L-3) = 1 := by omega")&&S.includes("(q 3 + carry q 3) % 10 + (q 2 + carry q (L-3)) % 10 at ge3"));
  const grow=find([5,7,4,9],1);
  check("surviving second G profile has sixteen exact correlated rows",grow.length===16&&grow.every(r=>r.q[0]===14&&r.low[1]===1&&[1,2,3].every(i=>r.q[i]===[0,2,2,7][i]+9*r.high[i]&&r.low[i+1]===r.high[i])));
  check("fourteen fourth output excluded for growing second edge",find([5,7,4,14],1).length===0&&S.includes("have hlastBound : nextColumns q L 3 ≤ 12"));
  check("three width-three boundaries use actual successor symmetry",(S.match(/growing_width_three_mirror (?:q L hL3 hG|b B hB3 hbG)/g)||[]).length===3);
  check("main eliminates NG second only through supplied older joins",S.includes("second_nongrowing_profile\n        b B hb hB hbNG")&&S.includes("third_all_clock_profile\n        c C hc")&&S.includes("fourth_all_clock_impossible v V hv")&&S.includes("have hc3out")&&S.includes("have hv3out"));
  check("final B lower bound derived internally",S.includes("have hB : 4 ≤ B := by\n    by_cases hlarge")&&S.includes("have hBwidth : B+1 = A"));
  const def=api.supporting_predicate_definitions.CanonicalFourIncoming;
  check("numeric result retains four actual canonical ancestors and all four joins",["Canonical (orbit n 3) a A","Canonical (orbit n 2) b B","Canonical (orbit n 1) c C","Canonical n v V"].every(s=>def.includes(s))&&(def.match(/∀ i, i </g)||[]).length===4);
  const core=s=>{const i=s.indexOf("  obtain ⟨a, A, ha, haAdm");return s.slice(i,s.indexOf("  have ha3 :",i));};
  check("complete canonical witness/join construction is byte-exact to prior return",core(N)===core(authorInput.priorNumeric));
  check("four canonical transport calls preserve the supplied target",(N.match(/:=\n\s+canonical_step_pair_predecessor /g)||[]).length===4&&N.includes("canonical_step_pair_predecessor (orbit n 3) d L"));
  check("actual time transport retains exact k/d/L and explicit k>=4",api.endpoints[2].header.includes("(hk : 4 ≤ k)")&&api.endpoints[2].header.includes("Canonical (orbit 196 k) d L")&&N.includes("(LychrelCertificates.orbit_add 196 (k-4) 4).symm"));
  check("no source admissions, generated private resolvers, or stronger resource options",! /\b(?:sorry|admit|native_decide|run_tac)\b/.test(S+"\n"+N)&&! /^(?:unsafe |axiom |elab |initialize )/m.test(S+"\n"+N)&&[S,N].every(s=>s.includes("set_option maxHeartbeats 2000000")&&s.includes("set_option Elab.async false")));
  check("scope remains pending with no whole-orbit or occurrence claim",idx.native===null&&idx.mathematical_scope.no_existence_or_occurrence_claim===true&&idx.mathematical_scope.no_whole_P196_claim===true&&idx.mathematical_scope.no_oldest_clock_claim===true);
  const proofNames=[...S.matchAll(/^(?:private )?theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
  const bodyIdentities=proofNames.map(name=>({name,git_blob:gitBlob(decl(S,name)),chars:decl(S,name).length}));
  return {schema:"p196-101499-independent-source-mechanical-v1",status:"INDEPENDENT_SOURCE_PASS_NATIVE_PENDING",check_count:checks.length,checks,independent_fixed_queries:independent,positions:3124,creation_inverses:creation,selected_source_delta:delta,all_generic_proof_bodies:bodyIdentities,public_types:api.endpoints,limitations:{Lean_execution:false,Python_execution:false,graph_or_census:false,provider_acquisition:false,ref_updates:false,actual_occurrence_established:false}};
}
