function verifyOriginal18SixthIndependent(input) {
  const rows=[]; const ck=(id,ok,evidence=null)=>{rows.push({id,status:ok?"PASS":"FAIL",evidence});if(!ok)throw Error(id);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), compact=s=>s.replace(/\s+/g,"");
  const U=new Function(input.utility.text+";return P196RawDataBytes;")();
  const rid=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const identity=(id,s,p)=>{const r=rid(s);ck(id,r.computed_git_blob===(p.git_blob||p.computed_git_blob)&&(p.bytes===undefined||r.bytes===p.bytes)&&(p.sha256===undefined||r.sha256===p.sha256));return r;};
  identity("independent utility",input.utility.text,input.utility.record);
  identity("complete author input",input.author.input,input.author.input_record);
  identity("complete author verifier",input.author.verifier,input.author.verifier_record);
  identity("complete author checks",input.author.result,input.author.result_record);
  identity("complete author index",input.author.index,input.author.index_record);
  const a=JSON.parse(input.author.input), ai=JSON.parse(input.author.index), f=a.files;
  const s=f.source.content,audit=f.audit.content,ty=JSON.parse(f.types.content),api=JSON.parse(f.api.content),cl=JSON.parse(f.closure.content),contract=JSON.parse(f.contract.content);
  const pn="original88_retained_donor_fifth_zero_of_first_bit_zero",n="original88_retained_donor_sixth_departure_of_first_bit_zero",dn="actual196_five_two_seven_nine_first_departure";
  ck("input scope",input.schema==="p196-original18-sixth-independent-input-v1"&&Object.keys(f).length===7);
  for(const [k,v] of Object.entries(f))identity("artifact "+k,v.content,v);
  ck("selected source",f.source.git_blob==="e725e8b9a0f19376ba57db2c086706f04b4d803c");
  ck("selected audit",f.audit.git_blob==="f5d399dd9066b05cf4b9ef35d73e6b59ad941204");
  for(const [role,p] of Object.entries(input.independent_reads))ck("direct read agrees "+role,f[role].content===p.text&&f[role].git_blob===p.record.computed_git_blob);
  function lexical(t) {
    let depth=0,line=false,str=false,out="";
    for(let i=0;i<t.length;i++){
      const c=t[i],d=t[i+1];
      if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}
      if(str){if(c==="\\"){out+="  ";i++;continue;}if(c==='"')str=false;out+=" ";continue;}
      if(depth){if(c==="/"&&d==="-"){depth++;out+="  ";i++;}else if(c==="-"&&d==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}
      if(c==="-"&&d==="-"){line=true;out+="  ";i++;continue;}
      if(c==="/"&&d==="-"){depth++;out+="  ";i++;continue;}
      if(c==='"'){str=true;out+=" ";continue;}out+=c;
    }
    return {depth,str,text:out};
  }
  function declaration(t,name) {
    const re=new RegExp("^(?:private )?theorem "+name+"\\b","m"),m=re.exec(t);if(!m)throw Error("declaration "+name);
    const at=m.index, nameAt=at+m[0].length, end=t.indexOf(" := by",nameAt);if(end<0)throw Error("header delimiter "+name);
    let p=nameAt,args=[];
    while(p<end){while(/\s/.test(t[p]))p++;if(t[p]===":")break;if(t[p]!=="(")throw Error("binder "+name+" "+p);let j=p+1,d=1;for(;j<end&&d;j++){if(t[j]==="(")d++;if(t[j]===")")d--;}if(d)throw Error("binder end");const inner=t.slice(p+1,j-1);let level=0,col=-1;for(let k=0;k<inner.length;k++){if("([{".includes(inner[k]))level++;if(")]}".includes(inner[k]))level--;if(inner[k]===":"&&!level){col=k;break;}}if(col<0)throw Error("binder colon");const names=inner.slice(0,col).trim().split(/\s+/);for(const arg of names)args.push({name:arg,type:inner.slice(col+1).trim()});p=j;}
    return {at,end,name,header:t.slice(at,end),caller:t.slice(nameAt,p),args,result:t.slice(p+1,end).trim()};
  }
  function strip(t){t=t.trim();while(t[0]==="("){let d=0,end=-1;for(let i=0;i<t.length;i++){if(t[i]==="(")d++;if(t[i]===")"){d--;if(!d){end=i;break;}}}if(end!==t.length-1)break;t=t.slice(1,-1).trim();}return t;}
  function conjuncts(t){t=strip(t);if(/^[∃∀]/.test(t))return[t];let d=0,at=0,v=[];for(let i=0;i<t.length;i++){if("([{⟨".includes(t[i]))d++;if(")]}⟩".includes(t[i]))d--;if(!d&&t[i]==="∧"){v.push(strip(t.slice(at,i)));at=i+1;}}v.push(strip(t.slice(at)));return v;}
  function flatten(t){const v=conjuncts(t);return v.length===1?v:v.flatMap(x=>conjuncts(x).length>1?flatten(x):[x]);}
  function tuple(t,from){let at=t.indexOf("⟨",from),d=0,begin=at+1,v=[];if(at<0)throw Error("tuple");for(let i=at;i<t.length;i++){if(t[i]==="⟨")d++;if(t[i]==="⟩"){d--;if(!d){v.push(t.slice(begin,i).trim());return v;}}if(t[i]===","&&d===1){v.push(t.slice(begin,i).trim());begin=i+1;}}throw Error("tuple end");}
  const dec=declaration(s,n),parent=declaration(a.parent.source.content,pn),dep=declaration(a.departure.actual_source,dn);
  ck("full18 binders",dec.args.length===18);
  ck("literal inherited caller",dec.caller===parent.caller);
  ck("public args metadata",eq(dec.args,ty.arguments)&&eq(dec.args,api.endpoints[0].arguments));
  ck("public full header",dec.header===ty.full_header&&dec.header===api.endpoints[0].full_header);
  ck("public full result",dec.result===ty.full_result&&dec.result===api.endpoints[0].result);
  ck("parent full header",parent.header===ty.parent_full18_header&&api.public_suppliers[0].full_header===parent.header);
  ck("accepted full9 header",dep.args.length===9&&dep.header===api.public_suppliers[1].full_header);
  ck("audit exact full header",audit.includes(dec.header.replace("theorem "+n,"example")+" := by"));
  ck("audit exact full application",audit.includes("exact "+n+"\n    t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c\n    hK hRows he hPrefix hwOne"));
  ck("free original bits",dec.args.some(x=>x.name==="f13"&&x.type==="Nat")&&dec.args.some(x=>x.name==="u17c"&&x.type==="Nat")&&!dec.args.some(x=>x.name!=="f13"&&/f13\s*≤/.test(x.type)));
  ck("original width and selected guard",dec.args.find(x=>x.name==="hK").type==="28 ≤ K"&&dec.args.find(x=>x.name==="hwOne").type==="w17c = 1");
  ck("no added late guard",!dec.args.some(x=>/110|t\s*≥|18\s*≤\s*t|36\s*≤\s*t/.test(x.type)));
  const old=conjuncts(parent.result),cur=conjuncts(dec.result);
  ck("outer14 to15",old.length===14&&cur.length===15);
  for(let i=0;i<14;i++)ck("literal old outer "+i,old[i]===cur[i]);
  ck("outer metadata",eq(old,ty.parent_result_fields)&&eq(cur,ty.result_fields));
  const guard=cur[14],og=old[13];
  ck("guard unchanged",guard.startsWith("u17c = 0 →\n      ∃ d : Nat → Nat,")&&og.startsWith("u17c = 0 →\n      ∃ d : Nat → Nat,"));
  const oldD=flatten(og.slice(og.indexOf("∃ d : Nat → Nat,")+"∃ d : Nat → Nat,".length));
  const newD=flatten(guard.slice(guard.indexOf("∃ d : Nat → Nat,")+"∃ d : Nat → Nat,".length));
  ck("same d result counts",oldD.length===13&&newD.length===29);
  for(let i=0;i<13;i++)ck("retained d fact "+i,oldD[i]===newD[i]);
  for(let i=0;i<15;i++)ck("physical field "+i,newD[13+i]===ty.new_physical_fields[i]);
  const W="(((K-1)-1)-1)",L="((K-1)-1)";
  const expectedDeparture=dep.result.replace(/\bk\b/g,"(t-18)").replace(/\bW\b/g,W)+" ∧\n        i = 5 ∧ columnSum v V 5 = 18";
  ck("retained full65 plus2",newD[28]===expectedDeparture&&ty.specialized_departure_result===expectedDeparture&&ty.retained_departure_result===dep.result);
  const pterms=tuple(s,dec.end),rterms=tuple(s,s.indexOf("  refine ⟨",dec.end)),dterms=tuple(s,s.indexOf("  obtain ⟨d,",dec.end)),aterms=tuple(s,s.indexOf("  obtain ⟨dep_p",dec.end)),fterms=tuple(s,s.lastIndexOf("  exact ⟨d,"));
  const baseTerms=tuple(a.departure.actual_source,a.departure.actual_source.lastIndexOf("  exact ⟨p,"));
  ck("parent constructor14",pterms.length===14&&rterms.length===15&&eq(pterms,rterms.slice(0,14)));
  ck("same d constructor14",dterms.length===14&&eq(dterms,fterms.slice(0,14)));
  ck("accepted constructor76",baseTerms.length===76&&aterms.length===76&&aterms.every((x,i)=>x==="dep_"+baseTerms[i]));
  ck("final constructor107",fterms.length===107&&eq(fterms.slice(29,105),aterms)&&eq(fterms.slice(105),["hFirstFive","hOldestEighteen"]));
  const expectedPhysicalNames=["hf13Bound","hX","hAlphaZero","hBetaZero","hGammaF","hq15Fifth","hp14Fifth","ha17Fifth","hr16Low6","hq15Low6","hp14Low6","ha17Low6","hdFifth","hdLow6","hdHigh6"];
  ck("all scalar constructor bindings",eq(fterms.slice(14,29),expectedPhysicalNames));
  const lc=lexical(s),la=lexical(audit);
  ck("selected lexical boundaries",lc.depth===0&&!lc.str&&la.depth===0&&!la.str);
  ck("one public one private",([...lc.text.matchAll(/^theorem\s+/gm)]).length===1&&([...lc.text.matchAll(/^private theorem\s+/gm)]).length===1);
  ck("ordinary trusted tactic surface",!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|by_contra|norm_num)\b/.test(lc.text));
  ck("unchanged local resource options",eq([...lc.text.matchAll(/^set_option\s+(.+)$/gm)].map(x=>x[1]),["autoImplicit false","Elab.async false"]));
  ck("axiom audit invocation",s.includes("#print axioms "+n));
  const helper=api.private_helpers[0];
  ck("literal helper in source and donor",s.includes(helper.body)&&a.private_helper_donor.source.includes(helper.body)&&helper.body===a.private_helper_donor.helper);
  ck("helper private and not imported",helper.imported_private_name===false&&a.private_helper_donor.imported===false&&/^private theorem nongrowing_zero_port_cell/m.test(s));
  ck("helper three physical calls",(s.slice(dec.end).match(/nongrowing_zero_port_cell/g)||[]).length===3);
  const F=a.source_closure_bodies["P196.Foundations.LychrelDigitSums"];
  for(const h of api.foundation_interfaces){const parsed=declaration(F,h.name);ck("Foundation exact "+h.name,parsed.header===h.full_header&&parsed.args.length===h.explicit_arguments);}
  const proof=s.slice(dec.end);
  const snippets=[
    "have hL7 : 7 ≤ "+L+" := by omega","have hW6 : 6 ≤ "+W+" := by omega",
    "heZero, ha4nine, hx4two, hd4, hdh5⟩ := hSelected huZero",
    "have hRowsCopy := hRowsOld",
    "(hr16Columns 5 (by omega)).symm.trans hr16Output",
    "(hq15Columns 5 (by omega)).symm.trans hq15Output",
    "(hp14Columns 5 (by omega)).symm.trans hp14Output",
    "have hf13Bound : f13 ≤ 1 := by omega",
    "simpa only [show 4+1=5 from rfl, hAIndex4, ha4nine, ha17High5One] using hADelay",
    "rw [ha17Columns 5 (by omega), ha17Low5, hADelayZero, Nat.add_zero] at hAEmission",
    "rw [hAIndex5, ha17High5One] at hABack",
    "rw [hDIndex5, hdh5] at hDBack",
    "rw [hda 5 (by omega), hdLow5, hDIndex5, Nat.add_zero] at hDEmission",
    "rw [hd4, hdLow4]","rw [hdFifth, hdLow5]",
    dn+"\n      (t-18) d "+W+" hd (by omega) hd0 hd1 hd2 hd3",
    "(dep_hEarlier 5 (by omega) hLater).2.2.2.1",
    "simpa only [hFirstFive] using hdFifth",
    "rcases hCases with h14 | h15 | h16 | h17 | h18",
    "simpa only [hFirstFive] using h18.1"
  ];
  snippets.forEach((x,i)=>ck("physical proof boundary "+i,proof.includes(x)));
  for(const [row,prefix] of [["r16c","hr16"],["q15c","hq15"],["p14c","hp14"]]){
    ck("normalized high range "+row,proof.includes("change columnSum "+row+" "+L+" 5 + carry (columnSum "+row+" "+L+") ("+L+"-6) ≤ 9 at "+prefix+"Range"));
    ck("normalized low "+row,proof.includes("change carry (columnSum "+row+" "+L+") 6 = 0 at "+prefix+"Low6"));
    ck("normalized emitted cell "+row,proof.includes("change nextColumns (columnSum "+row+" "+L+") "+L+" 5 ="));
  }
  for(const h of ["hAlpha","hBeta","hGamma","ha17High6Bound","hdHigh6Bound"])ck("actual reflected bit "+h,proof.includes("have "+h+" : carry")&&proof.slice(proof.indexOf("have "+h+" :")).split("\n  have ")[0].includes("carry_bounded"));
  ck("no replacement representative",!/\b(?:canonical_exists|canonical_representation|Classical\.choose|Nat\.choose)\b/.test(lexical(proof).text));
  const generic=a.departure.generic_source;
  ck("earlier target projection exact",generic.includes("v i = 9 ∧ q i = 9 ∧ p i = 9 ∧ d i = 9 ∧"));
  ck("actual departure branch bounds",generic.includes("α ≤ 1 ∧ β ≤ 1 ∧ γ ≤ 1")&&generic.includes("d i = 2+2*α+β")&&generic.includes("d i = 6+2*α+β")&&generic.includes("d i = 10+2*α+β")&&generic.includes("d i = 14+2*α+β"));
  ck("proper actual row and width identifiers",proof.includes("columnSum dep_v dep_V 5")&&!/\bdepV\b/.test(proof));
  const joins=tuple(s,s.indexOf("  obtain ⟨hp14Can"));
  ck("all38 donor fields extracted",joins.length===38);
  const donor=a.source_closure_bodies["P196Research82.Source35OriginalRowIdentification"];
  ck("same donor physical joins",donor.includes("nextColumns ( columnSum z L ) L i = columnSum q L i")&&donor.includes("nextColumns ( columnSum dy L ) L i = columnSum z L i")&&donor.includes("nextColumns ( columnSum dx L ) L i = columnSum dy L i")&&donor.includes("nextColumns ( columnSum a ( L - 1 ) ) ( L - 1 ) i = columnSum dx L i"));
  const nodes=cl.nodes,edges=[];
  ck("closed graph25",nodes.length===25&&Object.keys(a.source_closure_bodies).length===25);
  for(const node of nodes){const body=a.source_closure_bodies[node.module];identity("closure "+node.module,body,node);const im=[...lexical(body).text.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);ck("imports "+node.module,eq(im,node.imports));for(const target of im.filter(m=>/^P196(?:\.|Research)/.test(m))){ck("edge "+node.module+" -> "+target,typeof a.source_closure_bodies[target]==="string");edges.push({from:node.module,to:target});}}
  ck("closed graph37 edges",edges.length===37&&eq(edges,cl.edges));
  ck("full graph order",cl.topological_order.length===25&&new Set(cl.topological_order).size===25&&nodes.every(n=>cl.topological_order.includes(n.module)));
  for(const e of edges)ck("order "+e.from+" -> "+e.to,cl.topological_order.indexOf(e.to)<cl.topological_order.indexOf(e.from));
  ck("selected f2aad only",nodes.some(n=>n.module==="P196Research82.Source35OriginalRowIdentification"&&n.git_blob==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4")&&!nodes.some(n=>n.git_blob==="babc3348d95c38e983c948a7913ece850b6a7bda"));
  ck("no unrelated full13 context",!nodes.some(n=>/ZeroGapSource35SelectedDonorFifthZero|ZeroGapSource35SelectedEzeroSixthCorrelation/.test(n.module)));
  ck("source graph root",a.source_closure_bodies[cl.root]===s&&cl.root===ty.module);
  for(const role of ["source","audit","api","types"])identity("parent "+role,a.parent[role].content,a.parent[role]);
  identity("accepted actual source",a.departure.actual_source,a.departure.actual_identity);
  identity("accepted generic source",a.departure.generic_source,a.departure.generic_identity);
  ck("accepted source bytes held from291",a.departure.actual_source===input.accepted.actual_source&&a.departure.generic_source===input.accepted.generic_source);
  ck("accepted exact pins",a.departure.actual_identity.computed_git_blob==="643057d6a4f06490c09a3438864e093ece3d9320"&&a.departure.generic_identity.computed_git_blob==="0fe57aee29e7423938d8b60a2af8adb9fea6de10");
  ck("accepted authority reused",a.departure.accepted_by_root==="f0c83143ee5e0a677cefcaf6354b4f535e1fca8d"&&input.accepted.independent_review==="6a1b5446d45af752fd62bb0c29f8685513241c9e");
  const iv=a.complete_inverse;
  identity("complete inverse",JSON.stringify(iv,null,2)+"\n",a.complete_inverse_identity);
  const pairs=[...iv.files,...iv.header_correspondences,...iv.departure_correspondences,...iv.unpublished_history,...iv.metadata_history,...iv.source_repairs];
  ck("full inverse pairs",pairs.length===18);
  let steps=0;
  for(const p of pairs){
    identity("before "+p.label,p.before,p.before_identity);identity("after "+p.label,p.after,p.after_identity);
    let current=p.before;
    for(const st of p.stages){ck("forward stage "+p.label+" "+steps,current.slice(st.offset,st.offset+st.before.length)===st.before);current=current.slice(0,st.offset)+st.after+current.slice(st.offset+st.before.length);steps++;}
    ck("forward whole "+p.label,current===p.after);
    for(const st of [...p.stages].reverse()){ck("reverse stage "+p.label+" "+st.offset,current.slice(st.offset,st.offset+st.after.length)===st.after);current=current.slice(0,st.offset)+st.before+current.slice(st.offset+st.after.length);}
    ck("inverse whole "+p.label,current===p.before);
  }
  ck("full inverse21 positions",steps===21&&iv.counts.stages===21&&iv.counts.positions===21);
  for(const p of iv.files)ck("complete creation "+p.role,p.before===""&&p.after===f[p.role].content);
  for(const p of iv.literal_correspondences)ck("literal component "+p.label,p.before===p.after);
  const repair=iv.source_repairs[0];ck("one selected comment repair",iv.source_repairs.length===1&&repair.after===s&&repair.stages.length===1);
  ck("exact original comment defect",lexical(repair.before).depth===2&&repair.stages[0].before==="(t-18)-1/-2/-3"&&repair.stages[0].after==="(t-18)-1, (t-18)-2, and (t-18)-3");
  ck("all post-comment source unchanged",repair.before.slice(repair.before.indexOf("namespace "))===s.slice(s.indexOf("namespace ")));
  ck("private full-body newline explicit",helper.body.endsWith("\n")&&a.checker_boundary_qualification.kind==="single_terminal_LF");
  ck("unpublished binder history preserved",iv.unpublished_history.length===1&&iv.unpublished_history[0].after===repair.before);
  ck("exact full header inverse",iv.header_correspondences[0].before===parent.header&&iv.header_correspondences[0].after===dec.header);
  ck("exact audit header inverse",iv.header_correspondences[1].after===ty.imported_example_header);
  ck("exact specialized full departure inverse",iv.departure_correspondences[0].before===dep.result&&iv.departure_correspondences[0].after===expectedDeparture);
  ck("scalar room minimum",Math.max(28-1,0)-1===26&&Math.max(26-1,0)===25&&5<25&&6<=25);
  ck("bit weight bound",4+2+1===7&&2*9===18&&8+9*2>18);
  for(const f13 of [0,1]){
    const top=8+9*f13,X=Math.floor(top/8),tail=top%8;
    ck("base8 branch "+f13,X===1+f13&&tail===f13&&tail<2);
    const Q=2*X,P=2*Q,g=f13,A=10+f13,D=15;
    ck("three NG symbolic joins "+f13,2*P+g===top&&P+g<=9);
    ck("growing emitted cell "+f13,(A+1)%10===X&&Math.floor((A+0)/10)===1&&Math.floor((A+1)/10)===1);
    ck("same d emitted cell "+f13,D%10+(D+f13)%10===A&&Math.floor((D+f13)/10)===1&&Math.floor(D/10)===1);
  }
  ck("departure excluded bounds",Math.max(9,1)<15&&2+2+1<15&&6+2+1<15&&10+2+1<15);
  ck("boundaries preserved",contract.caller_premises_added===0&&contract.boundaries.T110_added===false&&contract.boundaries.original12_projection===false&&contract.boundaries.all_four_parent_claim===false&&contract.native_run===null&&contract.runtime_base===null&&contract.provider_carrier===null);
  ck("no forbidden operations",Object.values(a.operations).every(x=>x===false)&&Object.values(input.operations).every(x=>x===false));
  ck("author selected index",ai.source.git_blob===f.source.git_blob&&ai.audit.git_blob===f.audit.git_blob&&ai.complete_inverse.git_blob===a.complete_inverse_identity.git_blob);
  ck("source reading recorded",input.mathematical_review.status==="NO_CONCRETE_BLOCKER_FOUND_SOURCE_ONLY");
  const author=new Function(input.author.verifier+";return verifyOriginal88SelectedSixthDeparture;")()(a);
  ck("author712 exact once",author.checks===712&&author.failed.length===0&&JSON.stringify(author,null,2)+"\n"===input.author.result);
  return {schema:"p196-original18-sixth-independent-results-v1",status:"PASS_SOURCE_ONLY",checks:rows.length,failed:0,scope:{new_source:1,full_endpoints:1,explicit_arguments:18,parent_outer:14,current_outer:15,retained_d_facts:13,new_physical_facts:15,retained_departure_facts:65,retained_departure_terms:76,new_departure_facts:2,constructor_terms:107,source_nodes:25,source_edges:37},inverse:{pairs:18,stages:21,positions:21,literal_pairs:2},author_reproduced:712,native_executed:false,provider_acquisitions:0,scalar_census:false,records:rows};
}
