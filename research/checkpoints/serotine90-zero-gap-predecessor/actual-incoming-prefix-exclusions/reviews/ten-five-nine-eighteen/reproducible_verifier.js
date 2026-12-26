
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


function verifyTwoIncomingSource(input, h){
 const ck=[],check=(name,pass,evidence={})=>{ck.push({name,pass:!!pass,evidence});if(!pass)throw new Error(name);};
 const hash=h.gitBlob,count=(s,z)=>s.split(z).length-1;
 const {source:s,ng_checkpoint:base,inverse:d,api,audit,full_types,foundation,api_evidence:e,dependency_five,dependency_ten,pins}=input;
 function decls(src){
  const ms=[...src.matchAll(/^(private )?theorem ([A-Za-z][A-Za-z0-9_]*)\b/gm)],o={};
  ms.forEach((m,i)=>{let end=ms[i+1]?.index??src.length;const p=src.indexOf("\n#print",m.index);if(p>=0&&p<end)end=p;
   const text=src.slice(m.index,end).trimEnd(),cut=text.indexOf(" := by");
   o[m[2]]={private:!!m[1],text,header:text.slice(0,cut),body:text.slice(cut+7)};
  });return o;
 }
 function names(header){
  const ns=[];let depth=0,start=0;
  for(let i=header.indexOf("\n");i<header.length;i++){
   if(header[i]==="("){if(depth===0)start=i;depth++;}
   else if(header[i]===")"){depth--;if(depth===0){const p=header.slice(start+1,i),colon=p.indexOf(":");if(colon>=0){const n=p.slice(0,colon).trim();if(/^[A-Za-z][A-Za-z0-9_ ]*$/.test(n))ns.push(...n.split(/\s+/));}}}
   if(depth===0&&header[i]===":")break;
  }return ns;
 }
 const ns=decls(s),bs=decls(base);
 check("exact selected source and checkpoint Git identities",hash(s)===pins.source&&hash(base)===pins.ng_checkpoint);
 check("complete inverse embeds exact source pair",d.ng_checkpoint.text===base&&d.selected_source.text===s);
 let cur=base;const stages=[];
 for(const q of d.source_extension_stages){
  const p=q.character_offset;
  if(hash(cur)!==q.before_git_blob||cur.slice(p,p+q.before.length)!==q.before)throw new Error("forward "+q.label);
  cur=cur.slice(0,p)+q.after+cur.slice(p+q.before.length);
  if(hash(cur)!==q.after_git_blob)throw new Error("forward hash "+q.label);
  stages.push({stage:q.stage,label:q.label,before:q.before_git_blob,after:q.after_git_blob,position:p});
 }
 check("all five extension stages and intermediate identities exact",d.source_extension_stages.length===5&&cur===s,{stages});
 for(const q of [...d.source_extension_stages].reverse()){
  const p=q.character_offset;
  if(hash(cur)!==q.after_git_blob||cur.slice(p,p+q.after.length)!==q.after)throw new Error("reverse "+q.label);
  cur=cur.slice(0,p)+q.before+cur.slice(p+q.after.length);
  if(hash(cur)!==q.before_git_blob)throw new Error("reverse hash "+q.label);
 }
 check("full inverse recovers complete original NG checkpoint",cur===base);
 const creationBodies=new Map([[hash(base),base],[hash(full_types),full_types],[hash(input.api_text),input.api_text],[hash(audit),audit]]);
 check("all four complete creations and empty inverses exact",d.ancillary_and_initial_creations.length===4&&
 d.ancillary_and_initial_creations.every(c=>c.before===""&&creationBodies.get(c.after_git_blob)===c.after&&hash(c.after)===c.after_git_blob));
 check("all initial NG headers and proof bodies unchanged",Object.entries(bs).every(([k,v])=>ns[k]?.text===v.text),
 {names:Object.keys(bs)});
 check("exact six public endpoint names only",JSON.stringify(Object.keys(ns).filter(k=>!ns[k].private))===JSON.stringify(api.endpoints.map(x=>x.name)));
 check("all six literal source/API types exact",api.endpoints.every(a=>ns[a.name].header===a.full_type&&count(s,a.full_type+" := by")===1));
 const args=api.endpoints.map(a=>({name:a.name,args:names(a.full_type)}));
 check("full 9/9/8/8/10/10 argument names and total54 exact",args.every((x,i)=>JSON.stringify(x.args)===JSON.stringify(api.endpoints[i].argument_names)&&x.args.length===api.endpoints[i].explicit_arguments)&&args.map(x=>x.args.length).join(",")==="9,9,8,8,10,10"&&api.full_argument_total===54,{arguments:args});
 check("complete full-types file exact",full_types===api.endpoints.map(a=>a.full_type).join("\n\n")+"\n");
 check("every imported example has complete exact header boundary",api.endpoints.every(a=>count(audit,a.full_type.replace("theorem "+a.name,"example")+" := by")===1));
 check("every imported example invokes all arguments in order",api.endpoints.every(a=>audit.includes("  exact "+a.name+" "+a.argument_names.join(" "))));
 check("six exact source and six qualified imported axiom prints",api.endpoints.every(a=>count(s,"#print axioms "+a.name+"\n")===1&&count(audit,"#print axioms "+a.qualified+"\n")===1));
 check("exact two direct imports match frozen dependency sources",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(api.direct_imports.map(x=>"import "+x.module))&&hash(dependency_five)===pins.dependency_five&&hash(dependency_ten)===pins.dependency_ten);
 check("both direct dependencies import accepted Foundation only",[dependency_five,dependency_ten].every(z=>JSON.stringify(z.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"])));
 check("all nine accepted API excerpts match actual Foundation source",hash(foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2"&&Object.values(e.declarations).every(x=>foundation.slice(x.character_offset,x.character_offset+x.full_header.length)===x.full_header));
 check("both consumed pending public dependency headers match exactly",
 dependency_ten.includes(e.new_public_dependencies.outer_ten_full_header+" := by")&&dependency_five.includes(e.new_public_dependencies.five_two_full_header+" := by"));
 check("private NG cell uses SAME physical transition and emission orientations",
 ns.actual_nongrowing_cell.text.includes("(folded_carry_transition q L i hi hq.2.2.2.1).2.symm")&&
 ns.actual_nongrowing_cell.text.includes("(folded_emission_no_overflow q L i hi hq.2.2.2.1 hNG).symm")&&
 ns.actual_nongrowing_cell.text.includes("carry_bounded q L hq.2.2.1 (L - 1 - i) (by omega)"));
 const first=ns[api.endpoints[0].name].text,second=ns[api.endpoints[1].name].text;
 check("both NG proofs keep all four active columns and reflected indices",[first,second].every(z=>[0,1,2,3].every(i=>z.includes("actual_nongrowing_cell q L "+i+" hq"))&&[1,2,3].every(i=>z.includes("have ix"+i+" : L - 1 - "+i+" = L - "+(i+1)+" := by omega"))));
 check("first NG proof retains both q2 alternatives before using the fourth output",
 first.includes("have hq2 : q 2 = 9 ∨ q 2 = 14 := by omega")&&first.includes("rcases hq2 with h29 | h214")&&
 first.includes("scalar_zero_one_eighteen_impossible (q 3) (carry q (L - 4)) hb3 hh4 ht3 he3")&&
 first.includes("exact ⟨hq0, hq1, h214, hq3⟩"));
 check("second NG proof retains forced 2/11/6 profile and actual low3 zero",
 second.includes("have hq0 : q 0 = 2 := by omega")&&second.includes("have hq1 : q 1 = 11 := by omega")&&
 second.includes("have hq2 : q 2 = 6 := by omega")&&second.includes("have hl3 : carry q 3 = 0 := by")&&
 second.includes("(q 3) (carry q (L - 4)) hb3 hh4 ht3 he3"));
 const ac5=ns.all_clock_five_two_fourteen_eighteen_impossible.text;
 const ac10=ns.all_clock_ten_five_nine_eighteen_forces_nongrowing_five_two_fourteen_eighteen.text;
 check("both clock splits derive from actual binary carry bound",[ac5,ac10].every(z=>z.includes("carry_bounded q L hq.2.2.1 L (Nat.le_refl L)")&&z.includes("have hc : carry q L = 0 ∨ carry q L = 1 := by omega")&&z.includes("rcases hc with hNG | hG")));
 check("nongrowing branches derive source width from the supplied target width",[ac5,ac10].every(z=>z.includes("have hL : 4 ≤ L := by\n      simpa [nextWidth, hNG] using hW")));
 check("growing 5/2 branch invokes existing seven-argument dependency exactly",
 ac5.includes("exact growing_five_two_impossible q L hq (by omega) hG h0 h1")&&ac5.includes("have hWL : 4 ≤ L + 1 := by"));
 check("growing 10/5/9/18 interior branch uses exact full9 dependency and correct third result",
 ac10.includes("q L hq hL hG h0 (Or.inl h1) (Or.inr h2) (Or.inr h3)")&&ac10.includes("have h39 := hprefix.2.2.1"));
 check("growing source width3 is handled by actual extended-output symmetry",
 ac10.includes("by_cases hL : 4 ≤ L")&&ac10.includes("have hL3 : L = 3 := by omega")&&
 ac10.includes("columnSum_symmetric (extended q L) (L + 1) 0 (by omega)")&&
 ac10.includes("have heq : nextColumns q L 0 = nextColumns q L 3 := by")&&
 ac10.includes("simpa only [nextColumns, hG, Nat.one_ne_zero, if_false, hmirrorIndex]"));
 check("both full8 headers require only target width4, no extra source-width or clock premise",
 api.endpoints.slice(2,4).every(a=>a.full_type.includes("(hW : 4 ≤ nextWidth q L)")&&!a.full_type.includes("(hG")&&!a.full_type.includes("(hNG")&&!a.full_type.includes("(hL :")));
 const tr=ns.canonical_step_pair_predecessor.text;
 check("canonical helper derives actual canonical predecessor and complete representation",
 tr.includes("DecimalDigits.canonical_exists n hn")&&tr.includes("NormalizationBridge.canonical_admissible n a V ha")&&
 tr.includes("FoldedDecimal.representation_next\n    n a (columnSum a V) V ha (fun _ _ => rfl)"));
 check("canonical target width is identified from the SAME step-n value",
 tr.includes("(step n) e (nextWidth (columnSum a V) V) he).symm.trans")&&
 tr.includes("(DecimalQuantitativeMass.decimalLength_of_canonical (step n) d L hd)")&&tr.includes("rw [hW] at he hrep"));
 check("supplied digits are preserved by exact same-value paired-column equivalence",
 tr.includes("(ReverseAddInverse.same_width_step_eq_iff_pair_sums\n      (step n) (step n) d e L hd he).mp rfl")&&
 tr.includes("exact (hsame i hi).trans (hrep i hi)")&&tr.includes("exact ⟨a, V, ha, hv, hW, hjoin⟩"));
 const num=ns.two_reverse_add_ten_five_nine_eighteen_impossible.text;
 check("numeric theorem constructs both actual predecessors internally",
 num.includes("canonical_step_pair_predecessor (step n) d L hn1 hd")&&num.includes("canonical_step_pair_predecessor n a V hn ha"));
 check("numeric first clock0 preserves all four intermediate columns",
 num.includes("have hVL : V = L := by\n    simpa [nextWidth, hNG] using hW")&&num.includes("have hV : 4 ≤ V := by omega"));
 check("all eight SAME join orientations in the two numeric calls are exact",
 [0,1,2,3].every(i=>num.includes("((hjoin "+i+" (by omega)).symm.trans h"+i+")")&&
 num.includes("((hprior "+i+" (by omega)).symm.trans hq"+i+")")));
 const orbit=ns.actual196_ten_five_nine_eighteen_impossible.text;
 check("actual theorem retains k>=2 and derives genuine two preceding iterates",
 api.endpoints[5].full_type.includes("(hk : 2 ≤ k)")&&
 orbit.includes("DecimalDigits.orbit_positive 196 (by decide) k")&&
 orbit.includes("have hd' : Canonical (step (step (orbit 196 k))) d L := by")&&
 orbit.includes("simpa only [Lychrel196.orbit] using hd")&&
 orbit.includes("(orbit 196 k) d L hn hd' hL h0 h1 h2 h3"));
 check("numeric and actual full10 statements add no ancestor/existence/clock premises",
 api.endpoints.slice(4).every(a=>a.argument_names.length===10&&!/∃|carry/.test(a.full_type)));
 check("ordinary source has no holes, new axioms, or custom elaborator",
 !/\b(?:sorry|admit|axiom|unsafe|native_decide|elab|run_tac|implemented_by)\b/.test(s));
 check("resource options remain the NG checkpoint values",
 JSON.stringify(s.match(/^set_option .+$/gm))===JSON.stringify(base.match(/^set_option .+$/gm)));
 return {schema:"p196-ten-five-nine-eighteen-independent-mechanical-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",
 checks:ck,check_count:ck.length,passed:ck.filter(x=>x.pass).length,source:pins.source,argument_counts:[9,9,8,8,10,10],
 math_scope:"No arithmetic graph/census was executed. Local quotient/remainder implications and actual canonical transport were reviewed from the complete proof bodies.",
 zero_actions:{native:0,compiler:0,provider:0,payload:0,ref:0,census:0}};
}
