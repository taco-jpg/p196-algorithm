function checkThinLateExclusion(I){
 const pin=new Function(I.integrity_source+";return pin;")(),imports=new Function(I.import_parser+";return imports;")();
 const checks=[],need=(ok,label,details=null)=>checks.push({label,pass:!!ok,details});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>s.replace(/\s+/g,"").replaceAll("_root_.","");
 const tuple=p=>p==null?null:{bytes:p.bytes,sha256:p.sha256,blob:p.git_blob||p.blob};
 const verify=(body,p,label)=>need(eq(pin(body),tuple(p)),label);
 for(const[k,x]of Object.entries({source:I.source,audit:I.audit,imported:I.imported_audit,plan:I.plan,...I.parent_plans}))verify(x.body,x.pin,"exact "+k);
 const P=JSON.parse(I.plan.body),L=JSON.parse(I.parent_plans.late.body),S=JSON.parse(I.parent_plans.selectedS.body);
 const target=P.targets[0],module=target.module,endpoint=target.theorem_endpoints[0];
 need(P.targets.length===1,"singleton target");
 need(module==="P196.Direct196Overflow.BFourFourteenFourteenFifteenElevenLateExcluded","exact module");
 need(target.full_theorem_count===1&&target.definition_count===0&&target.definition_endpoints.length===0,"full1 no predicate");
 need(endpoint==="Direct196Overflow.BFourFourteenFourteenFifteenElevenLateExcluded.actual_four_fourteen_fourteen_fifteen_eleven_late_impossible","exact endpoint");
 verify(I.source.body,target.source,"target source tuple");verify(I.audit.body,target.audit,"target audit tuple");verify(I.imported_audit.body,target.imported_axiom_audit,"target imported audit tuple");
 const source=I.source.body,audit=I.audit.body,imported=I.imported_audit.body;
 need((source.match(/^theorem /gm)||[]).length===1,"one public theorem");
 need(!/^(?:private )?(?:def|axiom|opaque|unsafe)/m.test(source),"no new definitions axioms or unsafe declarations");
 need(!/\b(?:sorry|admit|native_decide|run_tac)\b|#eval/.test(source),"no holes native_decide or source execution");
 need(source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"),"explicit elaboration settings");
 const auditImports=imports(audit);need(eq(auditImports,[module]),"full audit sole import");
 need(eq(imports(imported),[module]),"imported audit sole import");
 const printPattern=/^#print axioms ([^\r\n]+)$/gm;
 need(eq([...source.matchAll(printPattern)].map(m=>m[1]),[endpoint]),"source exact complete axiom print");
 need(eq([...audit.matchAll(printPattern)].map(m=>m[1]),[endpoint]),"full audit exact complete axiom print");
 need(eq([...imported.matchAll(printPattern)].map(m=>m[1]),[endpoint]),"separate imported exact complete axiom print");
 const short=endpoint.split(".").at(-1);
 const begin=source.indexOf("theorem "+short),bodyStart=source.indexOf(":=",begin);
 const header=source.slice(begin+("theorem "+short).length,bodyStart).trim();
 const ab=audit.indexOf("example "),ae=audit.indexOf(":=",ab);
 need(ab>=0&&ae>=0&&norm(header)===norm(audit.slice(ab+"example ".length,ae)),"full audit entire theorem binder/result matches");
 need((audit.match(/^example\b/gm)||[]).length===1,"one full type assertion");
 need(norm(header)===norm("(t L : Nat) (d : Nat → Nat) (room : 6≤L) (late : 102≤t) (can : Canonical (orbit 196 t) d L) (head : wordPrefix (columnSum d L) 5=[4,14,14,15,11]) : False"),"public entrance exact room6 time102 can head5 only");
 need(norm(audit).includes(norm("_root_."+endpoint+" t L d room late can head")),"audit direct call same all binders");
 const lateModule="P196.Direct196Overflow.BFourFourteenFourteenFifteenElevenLateReturn";
 const sModule="P196.Direct196Overflow.BFiveTwelveTenTwelveNineExcluded";
 const late=I.all_sources[lateModule],sx=I.all_sources[sModule];
 const defName="FourFourteenFourteenFifteenElevenLateEarlierAt";
 const d0=late.indexOf("def "+defName),d1=late.indexOf("\ntheorem ",d0),definition=late.slice(d0,d1).trimEnd();
 const anchor="∃ (y z s : Nat → Nat) (K R N : Nat),",di=definition.indexOf(anchor);
 need(di>0,"parent literal six existential binders");
 need(norm(definition.slice(definition.indexOf(":=")+2,di))===norm("Canonical (orbit 196 t) d L ∧ wordPrefix (columnSum d L) 5=[4,14,14,15,11] ∧ 102≤t ∧ 11≤L ∧"),"four parent prefix conjuncts before witnesses");
 function splitTop(s){let a=0,b=0,c=0,st=0,out=[];for(let i=0;i<s.length;i++){if(s[i]==="(")a++;if(s[i]===")")a--;if(s[i]==="[")b++;if(s[i]==="]")b--;if(s[i]==="⟨")c++;if(s[i]==="⟩")c--;if(s[i]==="∧"&&!a&&!b&&!c){out.push(s.slice(st,i).trim());st=i+1;}}out.push(s.slice(st).trim());return out;}
 const fields=splitTop(definition.slice(di+anchor.length));
 need(fields.length===77,"all77 original inner fields parsed without rewriting parent");
 const match=source.match(/rcases history with ⟨([\s\S]*?)⟩\s*exact/);
 need(!!match,"single literal existential unpacking");
 const pat=match?match[1].split(",").map(s=>s.trim()):[];
 need(eq(pat.slice(0,10),["_","_","_","_","y","z","s","K","R","N"]),"parent witnesses kept in exact order");
 const bodyPat=pat.slice(10),selected={canS:51,wideS:54,clockS:55,headS:59};
 const expected={canS:"Canonical (orbit 196 (t-3)) s N",wideS:"10≤N",clockS:"99≤t-3",headS:"wordPrefix (columnSum s N) 5=[5,12,10,12,9]"};
 for(const[name,i]of Object.entries(selected)){need(bodyPat[i]===name,"rcases position "+name);need(norm(fields[i])===norm(expected[name]),"exact inherited field "+name);}
 need(bodyPat.length===61&&bodyPat[60]==="_","remaining17 inner fields retained in final wildcard conjunction");
 need(bodyPat.every((v,i)=>v==="_"||Object.entries(selected).some(([n,j])=>i===j&&v===n)),"no rebinding of unrelated inherited fields");
 need(source.includes("_root_.Direct196Overflow.BFourFourteenFourteenFifteenElevenLateReturn.actual_four_fourteen_fourteen_fifteen_eleven_late_history\n      t L d room late can head"),"exact parent history call and original premises");
 need(source.includes("unfold _root_.Direct196Overflow.BFourFourteenFourteenFifteenElevenLateReturn."+defName+" at history"),"exact public parent body unfolds");
 const sName="actual_five_twelve_ten_twelve_nine_impossible",sStart=sx.indexOf("theorem "+sName),sEnd=sx.indexOf(":=",sStart),sHeader=sx.slice(sStart+("theorem "+sName).length,sEnd);
 need(norm(sHeader)===norm("(t L : Nat) (d : Nat → Nat) (room : 6≤L) (late : 24≤t) (can : Canonical (orbit 196 t) d L) (head : wordPrefix (columnSum d L) 5=[5,12,10,12,9]) : False"),"complete S exclusion API contract");
 need(source.includes("_root_.Direct196Overflow.BFiveTwelveTenTwelveNineExcluded."+sName+"\n      (t-3) N s (by omega) (by omega) canS headS"),"same actual S time width digits passed directly");
 need(10>=6&&99>=24,"width/time weakening constants valid");
 need((source.match(/\bby omega\b/g)||[]).length===2,"only two scalar weakening goals");
 const all={...P.providers,...P.pending_providers,[module]:target};
 need(Object.keys(P.providers).length===157&&Object.keys(P.pending_providers).length===12,"157 inherited plus12 pending");
 need(Object.keys(all).length===170&&Object.keys(P.graph).length===170,"170 project nodes");
 const originNames=new Set([...Object.keys(L.providers),...Object.keys(S.providers)]),shared=Object.keys(L.providers).filter(m=>m in S.providers);
 need(shared.length===124,"124 shared original whole rows");
 for(const m of shared)need(eq(L.providers[m],S.providers[m]),"shared row literal "+m);
 need(originNames.size===157&&eq([...originNames].sort(),Object.keys(P.providers).sort()),"exact inherited union no extra rows");
 for(const m of originNames){const origin=L.providers[m]||S.providers[m];need(eq(P.providers[m],origin),"whole inherited row retained "+m);}
 need(P.inherited_provider_count===157&&P.accepted_provider_count===136&&P.historical_source_rows_with_null_object_metadata===21,"accepted and historical counts distinguished");
 const nulls=Object.entries(P.providers).filter(([m,r])=>r.object==null).map(([m])=>m);
 need(nulls.length===21&&nulls.every(m=>!(m in L.providers)),"only21 added historical object-null rows");
 for(const[m,r]of Object.entries(P.pending_providers))need(/PENDING|UNCOMPILED/.test(r.status)&&r.object==null,"pending no object/admission "+m);
 const pinEq=(a,b)=>eq(tuple(a),tuple(b));
 for(const[n,parent]of Object.entries({late:L,selectedS:S})){
  for(const[m,row]of Object.entries(parent.pending_providers)){
   const r=P.pending_providers[m];
   need(!!r&&pinEq(r.source,row.source)&&pinEq(r.audit,row.audit)&&eq(r.imports,row.imports),"frozen pending identity "+n+" "+m);
  }
  for(const row of parent.targets){
   const r=P.pending_providers[row.module];
   need(!!r&&pinEq(r.source,row.source)&&pinEq(r.audit,row.audit)&&eq(r.imports,row.imports),"frozen target becomes pending "+n+" "+row.module);
  }
 }
 need(P.pending_providers["P196.DigitCarry.TerminalGrowingSixthExclusion"].source.git_blob==="002416e3d382d77d80e515dd44c75b620343dcfb","selected corrected Sixth pin");
 need(P.pending_providers["P196.DigitCarry.TerminalGrowingSixthExclusion"].original_source.git_blob==="8c0a75a009517d2ef7f7b8e420ec23172cbd287d","original Sixth preserved separately");
 need(P.pending_providers["P196.DigitCarry.TerminalGrowingSixthExclusion"].audit.git_blob==="704904cb327755057ce5220ebd0e89fd411d9754","Sixth audit unchanged");
 need(P.pending_providers[sModule].source.git_blob==="1223413a4447e72649df704d9570f0caa2c9e527","exact pending S exclusion");
 const allNames=Object.keys(all),pos=new Map(P.topological_order.map((m,i)=>[m,i]));
 need(P.topological_order.length===170&&pos.size===170&&allNames.every(m=>pos.has(m)),"topological list exact complete unique nodes");
 const roots=new Set(P.standard_roots);need(eq([...roots].sort(),["Lean","Std"]),"only Lean and Std external roots");
 let edges=0;
 for(const[m,row]of Object.entries(all)){
  const b=I.all_sources[m];need(typeof b==="string","whole source available "+m);if(typeof b!=="string")continue;
  verify(b,row.source,"source identity "+m);
  const im=imports(b);need(eq(im,row.imports)&&eq(im,P.graph[m]),"actual direct imports match graph "+m);
  need(new Set(im).size===im.length,"no duplicate imports "+m);
  for(const d of im)if(d in all){edges++;need(pos.get(d)<pos.get(m),"actual import topological edge "+d+" -> "+m);}else need(roots.has(d),"external import root "+d);
 }
 need(edges===254&&P.project_import_edges===254,"254 actual project import edges");
 const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const d of P.graph[m])if(d in all)visit(d);}visit(module);
 need(seen.size===170&&allNames.every(m=>seen.has(m)),"all170 nodes reachable from sole target");
 need(!("P196.DigitCarry.TerminalSurvivingGrowthReturn" in all),"optional third terminal child absent");
 need(P.native_actions===0&&P.accepted_proof_replays===0&&P.object_reads===0&&P.provider_restorations===0&&P.host_actions===0&&P.ref_actions===0,"source-only authority boundaries");
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.late110-exclusion.peer-result.v1",status:failed.length?"FINDINGS":"PASS_SOURCE_API_MINIMAL_UNION_NATIVE_PENDING",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,public_contract:header,parent_definition:definition,selected_same_witness_fields:Object.fromEntries(Object.entries(selected).map(([n,i])=>[n,{zero_based_index:i,one_based_index:i+1,field:fields[i]}])),s_parent_contract:sHeader.trim(),graph:{inherited:157,accepted_literal:136,historical_object_null:21,pending:12,targets:1,nodes:170,project_edges:edges,shared_whole_rows:124},native_actions:0,qualification:"Distinct thin composition and metadata/source-import review only. Existing inherited proofs and six-column certificates were not executed or re-reviewed. This reviewer authored earlier late110/core peers and source closure inventory; those prior contributions are disclosed."};
}
