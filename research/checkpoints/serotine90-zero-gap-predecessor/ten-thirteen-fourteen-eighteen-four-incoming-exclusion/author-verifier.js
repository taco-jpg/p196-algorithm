function utf8(text) {
  const raw = unescape(encodeURIComponent(text));
  const bytes = new Uint8Array(raw.length);
  for (let i=0;i<raw.length;i++) bytes[i]=raw.charCodeAt(i);
  return bytes;
}
function sha1Bytes(bytes) {
  const length=bytes.length, size=Math.ceil((length+9)/64)*64, data=new Uint8Array(size);
  data.set(bytes);data[length]=128;
  const bits=BigInt(length)*8n;
  for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(i*8))&255n);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<size;off+=64){
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30)>>>0;b=a;a=t;
    }
    h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
  }
  return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlob(text){
  const bytes=utf8(text), prefix=utf8("blob "+bytes.length+"\0"), all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return sha1Bytes(all);
}
function pyfn(source,name) {
  const m=new RegExp("^def "+name+"\\(","m").exec(source);
  if(!m)throw Error("Missing function "+name);
  const r=/^(?:def |if __name__)/gm;r.lastIndex=m.index+1;
  const end=r.exec(source);
  return source.slice(m.index,end?end.index:source.length);
}
function pyConstants(source){
  const ms=[...source.matchAll(/^([A-Z_0-9]+)\s*=\s*/gm)],out={};
  for(let i=0;i<ms.length;i++){
    const m=ms[i],raw=source.slice(m.index+m[0].length,ms[i+1]?.index??source.length).trim();
    out[m[1]]=JSON.parse(raw);
  }
  return out;
}
function splitHeader(header){
  const lead=/^theorem ([A-Za-z0-9_'.]+)/.exec(header);
  if(!lead)throw Error("Missing theorem");
  const names=[];let i=lead[0].length;
  while(i<header.length){
    while(/\s/.test(header[i]||""))i++;
    if(header[i]===":")return {name:lead[1],args:names,result:header.slice(i+1).trim()};
    if(header[i]!=="(")throw Error("Unexpected binder "+i);
    const start=++i;let depth=1;
    for(;i<header.length&&depth;i++){if(header[i]==="(")depth++;if(header[i]===")")depth--;}
    if(depth)throw Error("Unbalanced binder");
    const body=header.slice(start,i-1),colon=body.indexOf(":");
    if(colon<1)throw Error("Missing binder type");
    names.push(...body.slice(0,colon).trim().split(/\s+/));
  }
  throw Error("No theorem result");
}
function runPair(before,after,stages){
  let f=before;
  for(const s of stages){
    if(gitBlob(f)!==s.before_git_blob)throw Error("Stage before "+s.label);
    if(s.occurrences!==s.positions.length)throw Error("Stage count "+s.label);
    for(const p of [...s.positions].reverse()){
      if(f.slice(p,p+s.old_text.length)!==s.old_text)throw Error("Stage old "+s.label);
      f=f.slice(0,p)+s.new_text+f.slice(p+s.old_text.length);
    }
    if(gitBlob(f)!==s.after_git_blob)throw Error("Stage after "+s.label);
  }
  if(f!==after)throw Error("Full forward");
  let b=after;
  for(const s of [...stages].reverse()){
    if(gitBlob(b)!==s.after_git_blob)throw Error("Reverse before");
    const delta=s.new_text.length-s.old_text.length,positions=s.positions.map((p,i)=>p+i*delta);
    for(const p of [...positions].reverse()){
      if(b.slice(p,p+s.new_text.length)!==s.new_text)throw Error("Inverse new "+s.label);
      b=b.slice(0,p)+s.old_text+b.slice(p+s.new_text.length);
    }
    if(gitBlob(b)!==s.before_git_blob)throw Error("Reverse after");
  }
  if(b!==before)throw Error("Full inverse");
  return true;
}
function verify(input){
 const checks=[];const ok=(id,c,e={})=>{if(!c)throw Error("FAIL "+id);checks.push({id,status:"PASS",...e});};const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_'.]+)\s*$/gm)].map(m=>m[1]);
 const header=(s,n)=>{const m=new RegExp("^theorem "+n+"\\s","m").exec(s);if(!m)throw Error(n);return s.slice(m.index,s.indexOf(" := by",m.index));};
 const def=(s,n)=>{const m=new RegExp("^def "+n+"\\s","m").exec(s);if(!m)throw Error(n);const e=s.indexOf("\n\n",m.index);return s.slice(m.index,e<0?s.length:e);};
 const decl=(s,n)=>{const m=new RegExp("^private (?:theorem|structure) "+n+"\\b","m").exec(s);if(!m)throw Error(n);const re=/^(?:private theorem |private structure |theorem |def |end )/gm;re.lastIndex=m.index+1;const next=re.exec(s);return s.slice(m.index,next?next.index:s.length).trimEnd();};
 function splitTop(s,t){let p=0,b=0,a=0,start=0;const out=[];for(let i=0;i<s.length;i++){if(s[i]==="(")p++;else if(s[i]===")")p--;else if(s[i]==="[")b++;else if(s[i]==="]")b--;else if(s[i]==="⟨")a++;else if(s[i]==="⟩")a--;if(!p&&!b&&!a&&s.startsWith(t,i)){out.push(s.slice(start,i).trim());start=i+t.length;i+=t.length-1;}}out.push(s.slice(start).trim());return out;}
 const strip=s=>s.replace(/\/-[\s\S]*?-\//g," ").replace(/--[^\n]*/g," ");
 const rows=input.rows,raw=rows[0],numeric=rows[1],attached=rows[2],g=raw.body,n=numeric.body,a=attached.body;
 ok("scope.public7-arguments61",input.api.endpoints.length===7&&eq(input.api.endpoints.map(e=>e.argument_count),[8,8,8,8,10,9,10])&&input.api.endpoints.reduce((s,e)=>s+e.argument_count,0)===61);
 ok("source.raw-pin",gitBlob(g)==="5cd13eac750431f537675684831466c226b25506");
 ok("source.numeric-pin",gitBlob(n)==="210ae1c68db4f26908094d3a831105f7bab9fb85");
 ok("source.attachment-pin",gitBlob(a)==="5655612e1fe5cd586cefd5dea39005d1b17f0c9b");
 for(const r of rows){
  ok("source.hash."+r.key,gitBlob(r.body)===r.source_git_blob&&utf8(r.body).length===r.source_bytes);
  ok("audit.hash."+r.key,gitBlob(r.audit)===r.audit_git_blob&&utf8(r.audit).length===r.audit_bytes);
  ok("source.module."+r.key,r.canonical_path==="lean/"+r.module.replaceAll(".","/")+".lean"&&r.body.includes("namespace "+r.module+"\n")&&r.body.trimEnd().endsWith("end "+r.module));
  ok("source.no-bypass."+r.key,!/\b(?:sorry|admit|axiom|native_decide|unsafe|run_cmd|run_elab|elab|implemented_by)\b|#eval/.test(strip(r.body)));
  ok("source.exact-prints."+r.key,eq([...r.body.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),r.names));
 }
 ok("raw.Foundation-only",eq(imports(g),["P196.Foundations.LychrelDigitSums"]));
 ok("numeric.raw-only",eq(imports(n),[raw.module]));
 ok("attachment.exact-two-imports",eq(imports(a),["P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNinePositiveFourthReturn",numeric.module]));
 ok("donor.exact011",gitBlob(input.donor011)==="e99b9ba22b0bd069483ed15beb2d9fb03aaeb7ea");
 ok("donor.exact-canonical-helper",gitBlob(input.canonical_helper_donor)==="93571cdfdd2c058bfae6f67f18a2ed3760f8d21f");
 const copied=["folded_step","Growth","growth_at","decimal_quotient_bounds","overflow_head","ordinary_head_one_false","growing_one_head","growth_affine_equation","growth_affine_small_delta"];
 for(const name of copied)ok("copied.declaration."+name,decl(g,name)===decl(input.donor011,name));
 ok("copied.canonical-predecessor",decl(n,"canonical_step_pair_predecessor")===decl(input.canonical_helper_donor,"canonical_step_pair_predecessor"));
 ok("copied.no-private-donor-import",!imports(g).some(m=>m.includes("P196Research82")||m.includes("Direct196Overflow")));
 const inv=input.inverse;
 for(const p of inv.creation_pairs)ok("inverse.creation."+p.key,p.before===""&&runPair(p.before,p.after,p.stages)&&input.records.some(r=>r.key===p.key&&r.body===p.after));
 for(const [key,p]of [["donor",inv.donor_specialization],["result",inv.parent_definition],["caller",inv.parent_header]])ok("inverse.correspondence."+key,runPair(p.before,p.after,p.stages));
 ok("inverse.complete-counts",eq(inv.counts,{full_creations:10,donor_specialization_stages:2,definition_stages:2,header_stages:2,total_stages:16,total_positions:16,copied_declarations:10}));
 ok("inverse.final-donor-exact",inv.donor_specialization.before===decl(input.donor011,"incoming_one_six_fourteen_small_false"));
 const finalHeader=header(g,"one_six_fourteen_one_incoming_impossible"),finalStart=g.indexOf(finalHeader),finalEnd=g.indexOf("\n\n#print axioms",finalStart);
 ok("inverse.final-specialization-exact",inv.donor_specialization.after===g.slice(finalStart,finalEnd).trimEnd());
 ok("inverse.final-specialization-two-spans",inv.donor_specialization.stages.length===2&&inv.donor_specialization.stages[1].old_text==="(5+d)+10*carry a 4"&&inv.donor_specialization.stages[1].new_text==="1+10*carry a 4");
 ok("donor.final-body-preservation",inv.donor_specialization.after.slice(inv.donor_specialization.after.indexOf("  have hb := carry_bounded"))===inv.donor_specialization.before.slice(inv.donor_specialization.before.indexOf("  have hb := carry_bounded")).replace("(5+d)+10*carry a 4","1+10*carry a 4"));
 for(const block of inv.copied_helper_blocks)ok("inverse.copied-block."+block.donor,gitBlob(block.body)===block.git_blob&&rows.some(r=>r.source_git_blob===block.selected_source&&r.body.includes(block.body)));
 for(const k of ["api","types","graph"]){const r=input.records.find(x=>x.key===k);ok("record.parsed."+k,r&&eq(JSON.parse(r.body),input[k]));}
 ok("records.source-and-audit",rows.every(r=>input.records.some(x=>x.key===r.key&&x.body===r.body)&&input.records.some(x=>x.key===r.key+"_audit"&&x.body===r.audit)));
 for(const e of input.api.endpoints){
  const r=rows.find(r=>r.module===e.module),name=e.declaration.slice(e.declaration.lastIndexOf(".")+1),h=header(r.body,name),p=splitHeader(h);
  ok("api.full-header."+name,e.header===h&&e.proof_boundary===h+" := by"&&eq(e.arguments,p.args)&&e.argument_count===p.args.length&&e.result===p.result);
  ok("audit.full-example."+name,r.audit.includes(h.replace("theorem "+name,"example")+" := by")&&r.audit.includes("exact "+e.declaration+"\n    "+e.arguments.join(" "))&&r.audit.includes("#print axioms "+e.declaration));
  const t=input.types.endpoints.find(x=>x.declaration===e.declaration);ok("types.full-header."+name,t&&t.header===h&&t.result===p.result&&eq(t.arguments,p.args));
 }
 ok("audits.seven-complete-examples",rows.reduce((s,r)=>s+[...r.audit.matchAll(/^example\b/gm)].length,0)===7);
 ok("definitions.full-five",Object.keys(input.api.support_definitions).length===5&&eq(input.types.support_definitions,input.api.support_definitions));
 for(const[name,text]of Object.entries(input.api.support_definitions))ok("definition.exact."+name,text.length>40&&rows.some(r=>r.body.includes(text))&&text.startsWith("def "+name+" "));
 ok("probe.original-code-pin",gitBlob(input.probe)==="ae1e3c303d7d118ee8a18aab7033e275bdb2d27e");
 ok("probe.original-result-pin",gitBlob(input.probe_result)==="4165623f10183e94cf896484640619b89205c4ce");
 const saved=JSON.parse(input.probe_result);
 ok("probe.qualification-retained",saved.status==="COMPUTATIONAL_NECESSARY_EQUATIONS_ONLY"&&saved.results.length===4&&saved.results.every(r=>r.growing.length===0)&&saved.results[3].nongrowing.length===0);
 let fixedCells=0;
 for(let i=0;i<3;i++){
  const p=input.profiles[i],r=saved.results[i];
  ok("profile.saved."+i,r.nongrowing.length===1&&eq(p.input,r.target)&&eq(p.x,r.nongrowing[0].pairs)&&eq([0,...p.l],r.nongrowing[0].low)&&eq([0,...p.h],r.nongrowing[0].high));
  const expected=["carry a K = 0",...p.x.map((x,j)=>"a "+j+" = "+x),...p.l.map((x,j)=>"carry a "+(j+1)+" = "+x),...p.h.map((x,j)=>"carry a (K-"+(j+1)+") = "+x)];
  const definition=def(g,p.name);ok("profile.complete13."+i,eq(splitTop(definition.slice(definition.indexOf("Prop :=\n")+9),"∧"),expected));
  for(let j=0;j<4;j++){
   const x=p.x[j],low=j?p.l[j-1]:0,high=j?p.h[j-1]:0,nextLow=p.l[j],nextHigh=p.h[j];
   ok("profile.fixed-cell."+i+"."+j,nextLow===Math.floor((x+low)/10)&&high===Math.floor((x+nextHigh)/10)&&p.input[j]+10*(nextLow+high)===2*x+low+nextHigh);
   fixedCells++;
  }
  const h=header(g,p.theorem),start=g.indexOf(h),end=g.indexOf("\ntheorem ",start+1),body=g.slice(start,end<0?g.length:end);
  ok("profile.source-width-and-clock."+i,h.includes("(hK : 4 ≤ K)")&&body.includes("by_cases hg : carry a K = 0")&&body.includes("carry_bounded a K ha.2.2.1 K"));
  for(let j=0;j<4;j++)ok("profile.transport-cell."+i+"."+j,body.includes("folded_step a K "+j+" "+(j?p.l[j-1]:0)+" "+(j?p.h[j-1]:0)+" "+p.input[j])&&body.includes("have hq"+j+" : a "+j+" = "+p.x[j]+" := by omega")&&body.includes("change carry a "+(j+1)+" = (a "+j+"+"+(j?p.l[j-1]:0)+")/10"));
  ok("profile.full-result-constructor."+i,body.includes("exact ⟨hg, hq0, hq1, hq2, hq3, hl1, hl2, hl3, hl4, hh1, hh2, hh3, hh4⟩"));
 }
 ok("profile.only-twelve-fixed-evaluations",fixedCells===12);
 ok("growing.correct-prior-high-law",g.includes("label : T+10*(l'+(e+h)/10)=x+e+l+h")&&g.includes("rw [prior'] at label"));
 ok("growing.ten-first-high-derived",decl(g,"growing_ten_thirteen_impossible").includes("have hh1 : carry a (K-1) = 1 := by omega"));
 ok("growing.five-free-affine-bit",decl(g,"growing_five_six_seventeen_impossible").includes("1 (carry a 2) 17")&&decl(g,"growing_five_six_seventeen_impossible").includes("have hb2 : carry a 2 ≤ 1"));
 ok("growing.two-affine-bound",decl(g,"growing_two_thirteen_impossible").includes("2 1 13")&&decl(g,"growing_two_thirteen_impossible").includes("g1.high_bound"));
 ok("growing.final-two-head-modes-retained",inv.donor_specialization.after.includes("1 5 1 _ _ _ _")&&inv.donor_specialization.after.includes("ha1,hh1"));
 ok("growing.final-third-nine-eighteen",inv.donor_specialization.after.includes("rcases hL3 with hzero | hone")&&inv.donor_specialization.after.includes("have ha2 : a 2=9 := by omega")&&inv.donor_specialization.after.includes("have ha2 : a 2=18 := by omega"));
 ok("growing.final-no-prior-first-carry-assumption",inv.donor_specialization.after.includes("have prior3 : (18+carry a (K-3))/10=1")&&inv.donor_specialization.after.includes("have hbit := g3.high_bound"));
 ok("width.no-strengthened-caller",input.api.endpoints[4].header.includes("(hL : 4 ≤ L)")&&input.api.endpoints[5].header.includes("(hL : 4 ≤ L)"));
 for(const[L,j]of [[4,0],[5,1],[6,2]])ok("width.symmetry."+L,L-1-3===j&&[10,13,14][j]!==18&&n.includes("change columnSum d "+L+" 3 = columnSum d "+L+" "+j+" at hs"));
 ok("width.seven-from-same-digits",n.includes("have hs := columnSum_symmetric d L 3 (by omega)")&&n.includes("have hcases : L = 4 ∨ L = 5 ∨ L = 6 := by omega"));
 ok("canonical.four-real-predecessor-calls",[...n.matchAll(/^\s+canonical_step_pair_predecessor /gm)].length===4&&n.includes("canonical_step_pair_predecessor (orbit n 3) d L")&&n.includes("canonical_step_pair_predecessor n c C hn hc"));
 ok("canonical.four-positive-states",n.includes("(DecimalDigits.orbit_positive n hn 3) hd")&&n.includes("(DecimalDigits.orbit_positive n hn 2) ha")&&n.includes("(DecimalDigits.orbit_positive n hn 1) hb"));
 for(const[x,previous,w,clock]of [["A","L","hAL","hAg"],["B","A","hBA","hBg"],["C","B","hCB","hCg"]])ok("canonical.nongrowing-width."+x,n.includes("have h"+x+"eq : "+x+" = "+previous+" := by\n    simpa only [nextWidth, if_pos "+clock+"] using "+w));
 for(const x of ["A","B","C","V"])ok("canonical.width-at-least-six."+x,n.includes("have h"+x+"6 : 6 ≤ "+x+" := by"));
 for(const[join,target]of [["hda","h"],["hab","hA"],["hbc","hB"],["hcv","hC"]])ok("canonical.full-four-column-use."+join,[0,1,2,3].every(i=>n.includes("(("+join+" "+i+" (by omega)).symm.trans "+target+i+")")));
 ok("actual.no-age-premise",!/\(h(?:k|age)\s*:/.test(input.api.endpoints[5].header)&&input.api.endpoints[5].argument_count===9);
 ok("actual.width-bound-on-same-target",n.includes("DecimalWidthGrowth.numeric196_width_bounds k")&&n.includes("have hW : W = L")&&n.includes("(orbit 196 k) d L hd")&&n.includes("have hk7 : 7 ≤ k := by omega"));
 ok("actual.four-earlier-steps",n.includes("have hage : k-4+4 = k := by omega")&&n.includes("(LychrelCertificates.orbit_add 196 (k-4) 4).symm")&&n.includes("hcan hL h0 h1 h2 h3"));
 ok("attachment.parent-pin",gitBlob(input.previous_source)==="4b4cc5bed550e858c74727d6c8747f81b7157e5c");
 const previousDef=input.previous_api.support_definitions.CanonicalFourIncomingPositiveReturn,currentDef=input.api.support_definitions.CanonicalFourIncomingTwoRestrictions;
 const pf=splitTop(previousDef.slice(previousDef.indexOf(",\n")+2),"∧"),cf=splitTop(currentDef.slice(currentDef.indexOf(",\n")+2),"∧");
 ok("attachment.all19-plus-one",pf.length===19&&cf.length===20&&eq(pf,cf.slice(0,19)));
 ok("attachment.exact-parent-caller",inv.parent_header.before===input.previous_api.endpoints.at(-1).header&&inv.parent_header.after===input.api.endpoints.at(-1).header);
 ok("attachment.same-eight-witnesses",currentDef.includes("∃ a A b B c C v V,")&&a.includes("have hparent := actual196_ten_five_nine_nine_positive_oldest_return\n    k d L hk hd hL h0 h1 h2 h3"));
 const guardDef=input.api.support_definitions.OldestFourteenEighteenReturn,guards=splitTop(guardDef.slice(guardDef.indexOf("Prop :=\n")+9),"→");
 ok("attachment.six-branch-guards",guards.length===7&&eq(guards.slice(0,6),["carry a A = 0","b 2 = 9","b 3 = 9","c 3 = 14","v 2 = 14","v 3 = 18"]));
 const fields=["4 ≤ V","v 0 = 10","v 1 = 4","v 2 = 14","v 3 = 18","carry v V = 1","carry v 1 = 1","carry v 2 = 0","carry v 3 = 1","carry v 4 = 1","carry v (V-1) = 0","carry v (V-2) = 1","carry v (V-3) = 1"];
 ok("attachment.thirteen-correlated-fields",eq(splitTop(guards[6],"∧"),fields));
 ok("attachment.last-reflected-cut-free",!guardDef.includes("V-4"));
 ok("attachment.same-actual-exclusion-call",a.includes("actual196_ten_thirteen_fourteen_eighteen_impossible\n            (k-4) v V hv hV hv0 hthirteen.1 hv2 hv3"));
 ok("attachment.old-return-retained",a.indexOf("have hreturnRetained := hreturn")<a.indexOf("rcases hreturn with hg | hng")&&a.includes("hprior, hreturnRetained, hpositive, hnew⟩"));
 ok("attachment.old-positive-field-retained",a.includes("hVC, hvc, hprior, hreturn, hpositive⟩ := hparent")&&currentDef.includes("PositiveOldestFourthReturn"));
 ok("attachment.h99-tail-exact",a.includes("obtain ⟨_, _, _, _, _, hthird, hfourths⟩ := h99")&&a.includes("exact ht.2")&&a.includes("hlarge.2.1, hlarge.2.2"));
 ok("attachment.other-branches-only-guarded",a.includes("intro haNG hb2 hb3 hc3 hv2 hv3")&&a.includes("h94.2.1")&&a.includes("h96.2.1")&&a.includes("h617.1"));
 const graph=input.graph,order=graph.topological_order;
 ok("graph.closed19",graph.nodes.length===19&&order.length===19&&new Set(order).size===19&&eq(graph.external_imports,["Std"]));
 for(const node of graph.nodes){
  const s=input.closure_sources[node.module];ok("graph.source."+node.module,typeof s==="string"&&gitBlob(s)===node.git_blob&&utf8(s).length===node.bytes&&eq(imports(s),node.imports));
  ok("graph.order."+node.module,node.imports.every(d=>d==="Std"||order.includes(d)&&order.indexOf(d)<order.indexOf(node.module)));
 }
 ok("graph.internal25",graph.nodes.reduce((s,n)=>s+n.imports.filter(d=>d!=="Std").length,0)===25);
 ok("graph.prior16-unchanged",input.previous_graph.nodes.every(p=>graph.nodes.some(q=>q.module===p.module&&q.git_blob===p.git_blob&&eq(q.imports,p.imports))));
 ok("scope.no-native-allocation",graph.native_allocation===null&&input.api.status==="SOURCE_ONLY_NATIVE_PENDING");
 return {schema:"p196-10131418-author-result-v1",status:"PASS",checks_passed:checks.length,checks,scope:{sources:3,endpoints:7,full_arguments:61,local_width:4,derived_target_width:7,derived_actual_age:7,copied_declarations:10,source_creations:10,total_inverse_stages:16,checked_existing_fixed_cells:12,prior_canonical_fields:19,new_conditional_fields:13,native_execution:false,new_census:false,provider_acquisition:false}};
}
return verify;
