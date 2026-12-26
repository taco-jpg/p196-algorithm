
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

function verifyTenFiveZeroNineReturn(input) {
  const checks=[]; const ck=(name,ok,detail=null)=>{if(!ok)throw Error(name);checks.push({name,pass:true,detail});};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const S=input.generic_source,N=input.numeric_source,A=input.api,J=input.inverse;
  const types=A.modules.flatMap(m=>m.endpoints);
  const strip=s=>s.replace(/\s+/g,"");
  function getType(src,name){const p=src.indexOf("theorem "+name+"\n");if(p<0)throw Error(name);const q=src.indexOf(" := by",p);return src.slice(p,q);}
  function args(header){
    let i=header.indexOf("\n")+1;const names=[];
    while(i<header.length){
      while(/\s/.test(header[i]||""))i++;
      if(header[i]!== "(")break;
      let depth=1,j=i+1;
      while(j<header.length&&depth){if(header[j]==="(")depth++;if(header[j]===")")depth--;j++;}
      const b=header.slice(i+1,j-1),colon=b.indexOf(":");
      if(colon<0)throw Error("binder");
      names.push(...b.slice(0,colon).trim().split(/\s+/));i=j;
    }
    return names;
  }
  ck("all six selected artifacts match their immutable Git identities",Object.entries(input.pins).every(([k,v])=>gitBlob(typeof input[k]==="string"?input[k]:JSON.stringify(input[k],null,2)+"\n")===v));
  ck("full public argument counts 23/10/10",eq(types.map(t=>t.explicit_arguments),[23,10,10]));
  ck("all full public source headers match API",types.every(t=>getType(t.module===A.modules[0].module?S:N,t.name)===t.full_type));
  ck("explicit binder names match all 43 arguments",types.every(t=>eq(args(t.full_type),t.argument_names)&&t.argument_names.length===t.explicit_arguments));
  ck("no generic clock assumption",!types[0].argument_names.some(x=>/NG|G$/.test(x)) && types[0].argument_names.length===23);
  ck("four admissibilities and three full supplied joins",["hv","hc","hb","ha","hVC","hvc","hCB","hcb","hBA","hba"].every(x=>types[0].argument_names.includes(x)));
  ck("sole generic width input is actual target width four",types[0].full_type.includes("(hW : 4 ≤ nextWidth a A)") && !types[0].full_type.includes("(hV :") && !types[0].full_type.includes("(hA :"));
  ck("exact four-column target without fifth premise",types[0].full_type.includes("(h3 : nextColumns a A 3 = 9)") && !types[0].full_type.includes("h4"));
  ck("generic result is a return rather than False",types[0].result==="FourIncomingReturn v c b a V C B A" && !types[0].full_type.endsWith("False"));
  ck("numeric target canonical function and width preserved",types[1].full_type.includes("Canonical (orbit n 4) d L") && types[1].result==="CanonicalFourIncoming n d L");
  ck("actual age four is explicit",types[2].full_type.includes("(hk : 4 ≤ k)") && types[2].result==="CanonicalFourIncoming (orbit 196 (k-4)) d L");
  const audits=[input.generic_audit,input.numeric_audit];
  ck("all three complete imported headers have exact delimiters",types.every(t=>{const a=t.module===A.modules[0].module?audits[0]:audits[1];const hdr=t.full_type.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");return a.split(hdr+" := by").length-1===1;}));
  ck("all imported calls use their full unspecialized argument order",types.every(t=>(t.module===A.modules[0].module?audits[0]:audits[1]).includes("exact "+t.fully_qualified_name+" "+t.argument_names.join(" "))));
  ck("numeric audit opens its profile namespace explicitly",input.numeric_audit.includes("open "+A.modules[0].module) && input.numeric_audit.includes("open "+A.modules[1].module));
  ck("exact selected source axiom-print counts", [...S.matchAll(/^#print axioms /gm)].length===1 && [...N.matchAll(/^#print axioms /gm)].length===2);
  const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  ck("direct imports are exactly existing two restrictions and new generic",eq(imports(S),A.modules[0].imports.map(x=>x.module)) && eq(imports(N),[A.modules[0].module]));
  ck("recursive old import closure is exactly three",A.recursive_old_imports.length===3 && imports(input.ten_dependency).length===1 && imports(input.five_dependency).length===1 && imports(input.ten_dependency)[0]==="P196.Foundations.LychrelDigitSums" && imports(input.five_dependency)[0]==="P196.Foundations.LychrelDigitSums");
  ck("no old source dependency or proof artifact is mutated",J.no_existing_source_mutation===true);
  const creation=[];
  for(const f of J.creation_files){
    if(f.before_source!=="" || f.stages.length!==1 || f.stages[0].position!==0)throw Error("creation");
    const s=f.stages[0];
    if(s.old!=="" || s.new!==f.after_source || gitBlob("")!==f.before_git_blob || gitBlob(s.new)!==f.after_git_blob)throw Error("creation identities");
    if(s.new.slice(0,s.new.length)!==s.new || s.new.slice(s.new.length)!=="")throw Error("creation inverse");
    creation.push({name:f.name,before:f.before_git_blob,after:f.after_git_blob,utf8_bytes:utf8(f.after_source).length,forward:true,inverse:true});
  }
  ck("all six complete creation inverses pass",creation.length===6);
  const d=J.numeric_six_stage_derivation;
  let f=d.before_source;
  for(const s of d.stages){if(gitBlob(f)!==s.before_git_blob)throw Error("numeric before");let out=f;for(const pos of [...s.positions].reverse()){if(out.slice(pos,pos+s.old.length)!==s.old)throw Error("numeric slice");out=out.slice(0,pos)+s.new+out.slice(pos+s.old.length);}if(gitBlob(out)!==s.after_git_blob)throw Error("numeric after");f=out;}
  let b=f;
  for(const s of [...d.stages].reverse()){if(gitBlob(b)!==s.after_git_blob)throw Error("inverse before");for(let i=s.positions.length-1;i>=0;i--){const p=s.positions[i]+i*(s.new.length-s.old.length);if(b.slice(p,p+s.new.length)!==s.new)throw Error("inverse slice");b=b.slice(0,p)+s.old+b.slice(p+s.new.length);}if(gitBlob(b)!==s.before_git_blob)throw Error("inverse after");}
  ck("six-stage sixteen-occurrence numeric derivation exact",d.stages.length===6 && d.stages.reduce((n,s)=>n+s.positions.length,0)===16 && f===N && b===d.before_source);
  ck("five copied private helpers are byte-exact donor declarations",J.exact_private_reuse.length===5 && J.exact_private_reuse.every(x=>S.includes(x.text)&&input.helper_donor.includes(x.text)&&gitBlob(x.text)===x.text_git_blob));
  ck("canonical transport helper is byte-exact",N.includes(J.exact_canonical_reuse.text)&&input.numeric_donor.includes(J.exact_canonical_reuse.text)&&gitBlob(J.exact_canonical_reuse.text)===J.exact_canonical_reuse.text_git_blob);
  ck("existing public growth restrictions reused directly",S.includes("growing_ten_five_zero_impossible q L hq (by omega) hG h0 h1 h2") && S.includes("growing_five_two_impossible q L hq (by omega) hG h0 h1"));
  ck("width-three growing boundary uses actual symmetry",S.includes("have hm := growing_width_three_mirror q L hL3 hG") && S.includes("rcases h3 with hfour | hfive | hsix | hnine <;> omega"));
  ck("oldest growing lower bound retains actual delayed coefficient",S.includes("(q 3 + carry q 3) % 10 + (q 2 + carry q (L-3)) % 10 at ge3") && S.includes("have hLower : 7 ≤ nextColumns q L 3"));
  ck("all nine support definitions are nonempty named declarations",Object.keys(A.full_support_definitions).length===9 && Object.entries(A.full_support_definitions).every(([name,x])=>typeof x==="string" && x.trim().length>0 && x.startsWith("def "+name) && /(?:\s|\()/.test(x.slice(("def "+name).length,("def "+name).length+1))));
  ck("all nine full support definitions appear byte-exact",Object.values(A.full_support_definitions).every(x=>S.includes(x)||N.includes(x)));
  ck("first fourth 4/9 split is explicit before the fourth edge",A.full_support_definitions.FirstAlternatives.includes("q 3 = 4") && A.full_support_definitions.FirstAlternatives.includes("q 3 = 9") && S.indexOf("have aCases")<S.indexOf("obtain ⟨hvG, hvNine, hvReturn⟩"));
  const recomputed=input.scalar_queries.map(q=>({name:q.name,...fixedPrefix(q.clock,q.outputs)}));
  ck("all ten bounded local queries reproduce exactly",eq(recomputed,input.scalar_records));
  ck("bounded work is exactly 3172 candidate positions",recomputed.length===10 && recomputed.reduce((n,r)=>n+r.positions,0)===3172);
  const byName=Object.fromEntries(recomputed.map(r=>[r.name,r]));
  ck("first predecessor retains exactly two fourth alternatives",eq(byName.first_nongrowing_full.final.map(r=>r.coefficients),[[5,2,10,4],[5,2,10,9]]));
  ck("second predecessor fourth correlations preserved",eq(byName.second_nongrowing_after_four.final.map(r=>r.coefficients[3]),[12]) && eq(byName.second_nongrowing_after_nine.final.map(r=>r.coefficients[3]),[9,14]));
  ck("third predecessor fourth correlations preserved",eq(byName.third_nongrowing_after_twelve.final.map(r=>r.coefficients[3]),[5]) && eq(byName.third_nongrowing_after_nine.final.map(r=>r.coefficients[3]),[4,9]) && eq(byName.third_nongrowing_after_fourteen.final.map(r=>r.coefficients[3]),[6]));
  ck("oldest growing fourth 4/5/6 alternatives are empty",["fourth_growing_after_four","fourth_growing_after_five","fourth_growing_after_six"].every(n=>byName[n].final.length===0));
  const oldest=byName.fourth_growing_after_nine.final;
  ck("all sixteen oldest rows preserve three reflected correlations",oldest.length===16 && oldest.every(r=>r.coefficients[0]===10&&r.low[1]===1&&[1,2,3].every(i=>r.coefficients[i]===[0,4,8,1][i]+9*r.high[i]&&r.low[i+1]===r.high[i])));
  ck("oldest terminal reflected cut remains genuinely unfixed",eq([...new Set(oldest.map(r=>r.high[4]))].sort(),[0,1]) && new Set(oldest.map(r=>r.coefficients.join(","))).size===8);
  const chains=[];
  for(const a of byName.first_nongrowing_full.final){
    const bs=(a.coefficients[3]===4?byName.second_nongrowing_after_four:byName.second_nongrowing_after_nine).final;
    for(const b of bs){
      const cs=({9:byName.third_nongrowing_after_nine,12:byName.third_nongrowing_after_twelve,14:byName.third_nongrowing_after_fourteen}[b.coefficients[3]]).final;
      for(const c of cs){
        const vs=({4:byName.fourth_growing_after_four,5:byName.fourth_growing_after_five,6:byName.fourth_growing_after_six,9:byName.fourth_growing_after_nine}[c.coefficients[3]]).final;
        for(const v of vs)chains.push({a,b,c,v});
      }
    }
  }
  ck("four-edge scalar composition retains only 9/9/9",chains.length===16 && chains.every(r=>r.a.coefficients[3]===9&&r.b.coefficients[3]===9&&r.c.coefficients[3]===9));
  for(const item of A.final_profiles){
    const r=chains[0][item.row],text=A.full_support_definitions[({a:"FirstProfile",b:"SecondProfile",c:"ThirdProfile"})[item.row]];
    const coeff=[...text.slice(0,text.indexOf("carry")).matchAll(/q ([0-3]) = (\d+)/g)].map(m=>Number(m[2]));
    const low=[...text.matchAll(/carry q ([1-4]) = (\d+)/g)].map(m=>Number(m[2]));
    const high=[...text.matchAll(/carry q \(L-([1-4])\) = (\d+)/g)].map(m=>Number(m[2]));
    if(!eq(coeff,r.coefficients)||!eq(low,r.low.slice(1))||!eq(high,r.high.slice(1)))throw Error("profile literals "+item.row);
  }
  ck("all 36 final coefficient/carry literals match surviving rows",true);
  ck("numeric result retains all four canonical states and full joins",N.includes("Canonical (orbit n 3) a A")&&N.includes("Canonical (orbit n 2) b B")&&N.includes("Canonical (orbit n 1) c C")&&N.includes("Canonical n v V")&&[...A.full_support_definitions.CanonicalFourIncoming.matchAll(/∀ i, i </g)].length===4);
  ck("canonical transport invoked once per real edge",[...N.matchAll(/:=\n\s+canonical_step_pair_predecessor /g)].length===4);
  ck("actual time attachment uses accepted orbit addition",N.includes("(LychrelCertificates.orbit_add 196 (k-4) 4).symm")&&N.includes("have hage : k-4+4 = k"));
  ck("no unsafe admissions or metaprogrammed proof shortcut",!/^(?:unsafe\s+|axiom\s+|elab\s+|initialize\s+|opaque\s+)/m.test(S+"\n"+N)&&! /\b(?:sorry|admit|native_decide|run_tac)\b/.test(S+"\n"+N));
  ck("source options and native-pending status are explicit",[S,N].every(s=>s.includes("SOURCE_ONLY_NATIVE_PENDING")&&s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&s.includes("set_option maxHeartbeats 2000000")));
  return {schema:"p196-ten-five-zero-nine-author-mechanical-v1",status:"BOUNDED_STATIC_SOURCE_PASS_NATIVE_PENDING",check_count:checks.length,checks,full_types:types,creation_inverses:creation,numeric_derivation_stages:6,numeric_derivation_occurrences:16,scalar_query_count:10,scalar_candidate_positions:3172,scalar_final_chains:chains,limitations:{Lean_execution:false,Python_execution:false,graph_or_census:false,full_row_existence:false,actual_orbit_occurrence:false,native_acceptance:false}};
}
