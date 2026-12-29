function compareActual010Peer(input,U,D,A){
 const observations=[];
 const b=role=>{const id=input.roles[role];if(!id||!input.pool[id])throw Error("Missing complete role "+role);return input.pool[id].body;};
 const j=role=>JSON.parse(b(role)),n=s=>String(s).replace(/\s/g,"");
 const need=(v,m)=>{if(!v)throw Error(m);};
 function outer(s){s=s.trim();for(;;){if(s[0]!=="("||s[s.length-1]!==")")return s;let d=0,all=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0&&i<s.length-1){all=false;break;}}if(!all)return s;s=s.slice(1,-1).trim();}}
 function split(s,op){let d=0,start=0,out=[];s=s.trim();for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))d++;else if(")]}⟩".includes(s[i]))d--;else if(d===0&&s.slice(i,i+op.length)===op){out.push(s.slice(start,i).trim());start=i+op.length;i+=op.length-1;}if(d<0)throw Error("Negative delimiter depth");}need(d===0,"Unclosed type delimiter");out.push(s.slice(start).trim());return out;}
 function skipLets(s,count){const lines=s.trim().split("\n");for(let i=0;i<count;i++)need(lines[i].trim().startsWith("let "),"Missing leading result let");return lines.slice(count).join("\n").trim();}
 const run=(name,fn)=>{try{observations.push({name,status:"PASS",evidence:fn()});}catch(e){observations.push({name,status:"FAIL",error:String(e)});}};
 let d,a,raw,groups,rawBody;
 run("complete_selected_original_and_direct_provider_bodies",()=>{
  need(Object.keys(input.pool).length===input.body_count,"Whole body count");
  for(const [sha,item]of Object.entries(input.pool)){const actual=U.rawIdentity(U.utf8Encode(item.body,33554432));U.assertIdentity(actual,item.record,sha);need(actual.computed_git_blob===sha,"Pool identity");}
  for(const [role,sha]of Object.entries(input.roles))need(input.pool[sha].roles.includes(role),"Role binding "+role);
  need(input.roles.selected_source==="3a7b5084ff726db2d6cc2aeaa277def819fe2d0c"&&input.roles.selected_audit==="1229acbe1123a8c4f09081998f39f9e5c4ac6202","Fixed repaired selection");
  return {whole_bodies:input.body_count,original_author_bodies:20,selected_source:input.roles.selected_source,selected_audit:input.roles.selected_audit};
 });
 run("corrected_full14_and_entire_imported_audit",()=>{
  d=D(b("selected_source"),"actual196010_second_profiles");a=A(b("selected_audit"));raw=D(b("raw_source"),"physical010_second_profiles");
  const args=["T","L","W","p","g","hT","hp","hg","hL","hu0","hcU","hcV","hcR","hG"];
  need(JSON.stringify(d.args)===JSON.stringify(args),"Full14 order");
  need(a.length===1&&JSON.stringify(a[0].args)===JSON.stringify(args),"Full14 audit order");
  need(n(a[0].header)===n(d.header)&&n(a[0].result)===n(d.result),"Entire source/audit type");
  need(n(a[0].proof)===n("actual196010_second_profiles "+args.join(" ")),"Complete direct imported application");
  const rawPremise=raw.header.split("\n").find(x=>x.includes("(hcR :"));
  const actualPremise=rawPremise.replace(/\bu\b/g,"(columnSum p L)");
  need(n(d.header).includes(n(actualPremise)),"Exact raw hcR substitution");
  for(const marker of ["(hT : 6 ≤ T)","(hL : 2 ≤ L)","Canonical (orbit 196 (T - 6)) p L","Canonical (orbit 196 (T - 3)) g W"])need(n(d.header).includes(n(marker)),"Actual boundary "+marker);
  need(n(d.result).startsWith(n("let u := columnSum p L let v := nextColumns u L let r := nextColumns v L")),"Three result lets");
  groups=split(skipLets(d.result,3),"∧");need(groups.length===7,"Seven full conclusion groups");
  return {public:14,audit:14,leading_lets:3,groups:7,minimum_T:6,minimum_L:2};
 });
 run("two_local_adapters_and_exact010_widths",()=>{
  const it=D(b("selected_source"),"iterPairs010"),clock=D(b("selected_source"),"earlier010_clock");
  const oldIt=D(b("template_source"),"iterPairs001"),oldClock=D(b("template_source"),"earlier001_clock");
  need(it.args.join(",")==="u,L,hcU,hcV,hcR"&&clock.args.join(",")==="T,hT","Only two small adapters");
  need(n(it.proof)===n(oldIt.proof)&&n(clock.proof)===n(oldClock.proof)&&n(clock.type)===n(oldClock.type),"Literal template proof reuse");
  const expected="iterPairs u L 3 = (L + 1, nextColumns (nextColumns (nextColumns u L) L) (L + 1))";
  need(n(it.result)===n(expected),"Final exact010 state");
  need(n(it.header).includes(n("(hcV : carry (nextColumns u L) L = 1)")),"Middle growth1");
  need(n(it.header).includes(n("(hcR : carry (nextColumns (nextColumns u L) L) (L + 1) = 0)")),"Final nongrowth at L+1");
  need(n(b("foundation")).includes(n("def nextWidth (q : Nat → Nat) (L : Nat) : Nat := if carry q L = 0 then L else L + 1")),"Exact nextWidth");
  need(n(clock.result)===n("T - 6 + 3 = T - 3"),"Exact clock");
  need(!/\bomega\b/.test(d.proof),"No public solver");
  return {helpers:2,max_Nat_value_arguments:1,widths:["L","L","L+1","L+1"],clock_boundary:6};
 });
 run("canonical_clock_and_same_bounded_map",()=>{
  const repr=D(b("foundation"),"iterPairs_representation"),same=D(b("prefix_obstruction"),"canonical_columns_agree"),orbit=D(b("foundation"),"orbit_add");
  need(repr.args.join(",")==="n,d,q,L,k,hcan,hrep"&&same.args.join(",")==="n,d,e,L,W,hd,he","Exact canonical API operands");
  need(n(same.result)===n("L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i"),"Canonical width/map orientation");
  need(n(orbit.result)===n("orbit n (a + b) = orbit (orbit n a) b"),"Orbit addition direction");
  for(const marker of [
   "NormalizationBridge.canonical_admissible _ _ _ hp",
   "iterPairs_representation (orbit 196 (T - 6)) p u L 3 hp (fun _ _ => rfl)",
   "rw [← LychrelCertificates.orbit_add, earlier010_clock T hT]",
   "DecimalPrefixObstruction.canonical_columns_agree (orbit 196 (T - 3)) d g (L + 1) W hd hg",
   "have hiL : i < L + 1 := by simpa only [hWidth] using hi",
   "exact (hm i hiL).symm.trans (hSame i hiL)",
   "rw [← hWidth] exact Nat.le_trans hL (Nat.le_succ L)",
   "rw [hMap 0 hZeroW]"
  ])need(n(d.proof).includes(n(marker)),"Canonical/map join "+marker);
  need(n(outer(groups[0]))===n("W = L + 1"),"Returned width direction");
  need(n(outer(groups[1]))===n("∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i"),"Entire active map");
  need(n(d.proof).includes(n("refine ⟨hWidth.symm, ?_, hPhysical, hMiddle, hTen, hEleven, hNine⟩")),"All conclusion groups assembled");
  return {canonical_calls:[4,7,7],same_supplied_g:true,map_domain:"every i<W",extra_map_premise:false};
 });
 run("entire_raw010_result_on_exact_supplied_G",()=>{
  rawBody=skipLets(raw.result,3);
  const mapped=rawBody.replace(/\(g 0\)/g,"(columnSum g W 0)").replace(/\(g 1\)/g,"(columnSum g W 1)");
  need(n(outer(groups[2]))===n(mapped),"Whole raw conclusion, not a projection");
  need(split(rawBody,"∧").length===12,"All12 raw groups");
  need(raw.args.length===9,"Full9 raw interface");
  need(n(d.proof).includes(n("physical010_second_profiles u L hu hL hu0 hcU hcV hcR hRaw")),"Exact full9 application");
  need(n(d.proof).includes(n("rw [hMap 0 hZeroW, hMap 1 hOneW] at hPhysical")),"Only exact output0/1 rewrite");
  need(n(d.proof).includes(n("have hData := hPhysical")),"Retained whole physical fact");
  return {raw_arguments:9,retained_raw_groups:12,SecondProfiles_whole:true,width_boundary_L2:true};
 });
 run("four_existing_projections_and_actual_carry_ports",()=>{
  const names=["middle_profile","ten_profile","eleven_profile","ten_nine_profile"];
  const ds=names.map(name=>D(b("raw_source"),name));
  need(ds.map(x=>x.args.length).join(",")==="9,10,10,11","Projection interfaces");
  const common="(u 1) (v 1) (r 1) (columnSum g W 0) (columnSum g W 1) (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 1)) hP";
  const suffixes=[""," hTenHead"," hElevenHead"," hTenHead hNineSecond"];
  names.forEach((name,i)=>need(n(d.proof).includes(n(name+" "+common+suffixes[i])),"Exact projection "+name));
  const sub=s=>s.replace(/\bx\b/g,"u 1").replace(/\by\b/g,"v 1").replace(/\bz\b/g,"r 1").replace(/\ba\b/g,"columnSum g W 0").replace(/\bw\b/g,"columnSum g W 1").replace(/\bb\b/g,"carry u (L - 2)").replace(/\bk\b/g,"carry v (L - 2)").replace(/\bj\b/g,"carry r (L - 1)");
  need(n(outer(groups[3]))===n(sub(ds[0].result)),"Complete middle phases");
  const ten=split(outer(groups[4]),"→"),eleven=split(outer(groups[5]),"→"),nine=split(outer(groups[6]),"→");
  need(ten.length===2&&n(ten[0])===n("columnSum g W 0 = 10")&&n(ten[1])===n(sub(ds[1].result)),"Ten bounds");
  need(eleven.length===2&&n(eleven[0])===n("columnSum g W 0 = 11")&&n(eleven[1])===n(sub(ds[2].result)),"Eleven bound");
  need(nine.length===3&&n(nine[0])===n("columnSum g W 0 = 10")&&n(nine[1])===n("columnSum g W 1 = 9"),"Ten/nine selections");
  const nf=split(outer(nine[2]),"∧"),rf=split(ds[3].result,"∧");
  need(nf.length===9&&rf.length===9,"Nine complete port facts");
  for(let i=0;i<6;i++)need(n(nf[i])===n(sub(rf[i])),"Retained coefficient/reflected fact"+i);
  const last=["carry v 2 = 1","carry v (L - 1) = 0","carry r 2 = 0"];
  for(let i=0;i<3;i++)need(n(nf[i+6])===n(last[i]),"Actual quotient port"+i);
  need(n(d.proof).includes(n("exact ⟨hx, hy, hz, hb, hk, hj, hv2.trans hc, hvBack.trans hh, hr2.trans hd⟩")),"Exact quotient-to-carry joins");
  return {projection_arguments:[9,10,10,11],ten_nine_coefficients:[4,9,4],reflected:[1,0,1],actual_extra_ports:[1,0,0]};
 });
 run("original_creation_and_minimal_two_file_repair",()=>{
  const creation=j("author_construction"),inv=j("repair_inverse");
  need(creation.creation_pairs.length===2,"Two original files");
  for(const pair of creation.creation_pairs){
   need(pair.before===""&&pair.edits.length===1,"Original creation only");
   const e=pair.edits[0];need(e.at===0&&e.before===""&&e.after===pair.after,"Whole original creation");
   const role=pair.path.includes("Imported")?"original_audit":"original_source";
   need(pair.after===b(role),"Actual original body");
  }
  need(inv.stages.length===2,"Two repair stages");
  for(const s of inv.stages){
   const beforeRole=s.file==="source"?"original_source":"original_audit",afterRole=s.file==="source"?"selected_source":"selected_audit";
   need(s.before_body===b(beforeRole)&&s.after_body===b(afterRole),"Four whole repair bodies");
   U.assertIdentity(U.rawIdentity(U.utf8Encode(s.before_body,33554432)),s.before,"Repair before");
   U.assertIdentity(U.rawIdentity(U.utf8Encode(s.after_body,33554432)),s.after,"Repair after");
   const x=s.insertion;
   need(x.text===" L)"&&U.utf8Encode(x.text).length===3,"Only missing width/closer");
   need(s.before_body.slice(0,x.utf16_offset)+x.text+s.before_body.slice(x.utf16_offset)===s.after_body,"Exact forward insertion");
   need(s.after_body.slice(0,x.utf16_offset)+s.after_body.slice(x.utf16_offset+x.text.length)===s.before_body,"Exact reverse deletion");
   need(U.utf8Encode(s.before_body.slice(0,x.utf16_offset),33554432).length===x.byte_offset,"Byte/character offset");
  }
  const old=b("original_source"),now=b("selected_source"),name="theorem actual196010_second_profiles";
  const oldStart=old.indexOf(name),newStart=now.indexOf(name);
  need(old.slice(old.indexOf(":= by",oldStart))===now.slice(now.indexOf(":= by",newStart)),"Public proof and suffix unchanged");
  return {original_creation:[2,2,2,3],repair:[2,2,2,4],inserted_bytes_per_file:3,old_pair_preserved:true};
 });
 run("qualified_author_history_and_native_boundary",()=>{
  const old=j("author_checks"),focus=j("repair_checks"),review=j("repair_review"),index=j("repair_index");
  need(old.total===7&&old.passed===7&&old.failed===0,"Original observer outcome retained");
  need(focus.passed===4&&focus.failed===0&&focus.invocation===1&&focus.old_seven_group_replay===0,"Author focused repair retained");
  need(review.material_finding.reporter===433&&review.material_finding.compiler_failure_observed===false,"Exact independent source finding");
  need(review.history.original_passed===7&&review.changes.insertions===2,"Original assurance qualified");
  need(index.source.computed_git_blob===input.roles.selected_source&&index.audit.computed_git_blob===input.roles.selected_audit,"Current author selection");
  need(input.formal_comparison_invocations===0&&input.native===0,"Peer input frozen before comparison");
  need(input.source_status==="REPAIRED_SOURCE_ONLY_NATIVE_PENDING","No native promotion");
  need(input.input_read_history.length===2&&input.input_read_history[0].status==="TOOL_ACTION_FAILED_UNKNOWN"&&input.input_read_history[1].status==="EXACT","Failed read plus bounded recovery");
  return {author_original7_preserved:true,author_focused4_preserved:true,peer_native:0,provider_replay:0,original_defect_preserved:true};
 });
 return {
  schema:"P196IndependentActual010PeerChecks/v1",
  status:observations.every(x=>x.status==="PASS")?"PASS_SOURCE_API_REPAIRED_ONLY":"FAIL_SOURCE_OBSERVATION",
  observations,total:observations.length,passed:observations.filter(x=>x.status==="PASS").length,failed:observations.filter(x=>x.status!=="PASS"),
  native:0,author_or_ancestor_replay:0,model_inverse_rank_execution:0,
  qualification:"One new static source/API/text-custody comparison on the author's repaired pair; no Lean/kernel execution."
 };
}
