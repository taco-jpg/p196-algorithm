function checkEarlyNine(input,H){
 const checks=[];const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});
 const api=input.api, sources=api.whole_sources;
 const byPin=new Map(sources.map(s=>[s.pin.git_blob,s]));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const s of sources){
  ck("source-pin:"+s.module,eq(H.pin(s.source_text),s.pin));
  ck("source-path:"+s.module,s.path.endsWith(s.module.replaceAll(".","/")+".lean.txt"));
 }
 for(const [role,rs] of [["own",api.own],["called",api.called]])for(const r of rs){
   const id=role+":"+r.module+":"+r.name,s=byPin.get(r.source.git_blob);
   ck(id+":source",!!s&&eq(s.pin,r.source));ck(id+":path",!!s&&r.source_file===s.path);
   ck(id+":reconstruct",r.type+r.separator+r.body===r.full);
   for(const f of ["full","type","body"])ck(id+":"+f+"-pin",eq(H.pin(r[f]),r[f+"_pin"]));
   const sp=r.span,bs=sp.byte_start??sp.start_byte,be=sp.byte_end??sp.end_byte;
   const bytes=H.utf8(s.source_text);
   ck(id+":span-range",Number.isInteger(bs)&&Number.isInteger(be)&&0<=bs&&bs<be&&be<=bytes.length);
   ck(id+":span-bytes",eq(Array.from(bytes.slice(bs,be)),Array.from(H.utf8(r.full))));
   if(sp.char_start!==undefined)ck(id+":span-chars",s.source_text.slice(sp.char_start,sp.char_end)===r.full);
   ck(id+":name",r.name.startsWith("anonymous_instance_") ? /\binstance\b/.test(r.full) : new RegExp("\\b(?:theorem|def|structure|inductive)\\s+"+r.name+"\\b").test(r.full));
 }

 for(const [k,n] of [["own",7],["called",26],["whole_sources",9],["prints",2]])ck("count:"+k,api[k].length===n);
 const src=input.source.text,own=n=>api.own.find(r=>r.name===n),called=n=>api.called.find(r=>r.name===n);
 ck("source:exact",eq(H.pin(src),input.source.pin));
 ck("source:one-import",eq([...src.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),["P196.W20ScalarT240.Terminal0SixElevenFourteen"]));
 ck("source:no-holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(src));
 ck("source:no-runtime",!src.includes("run_tac")&&!src.includes("IO.")&&!src.includes("#eval"));
 ck("source:options",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false"));
 ck("source:no-held73-run",!src.includes("WholeSuffix")&&!src.includes("WholeIncoming")&&!src.includes("Terminal73"));
 const publicNames=["caps_base_1736119_excluded","caps_next_base_1736119_excluded"];
 ck("public:only-two",eq(api.own.filter(r=>r.visibility==="public").map(r=>r.name),publicNames));
 for(const name of publicNames){
  const r=own(name);
  for(const t of ["(width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)","(base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)",".take 5=[17,3,6,11,9]",": False"])ck(name+":"+t,r.type.includes(t));
 }
 ck("wrapper:actual-modulo",own(publicNames[1]).type.includes("rows.getD ((base+80)%240) []"));
 ck("wrapper:allowed-next-base",own(publicNames[1]).body.includes("width rows hc (nextBase base)")&&own(publicNames[1]).body.includes("(nextBase_allowed base hb) hw hentry"));
 const main=own(publicNames[0]).body;
 ck("actual:five-calls",(main.match(/caps_forward_prefix width rows hc base hb/g)||[]).length===5);
 for(const [phase,depth,nextDepth] of [[0,5,4],[1,4,4],[2,4,4],[3,4,4],[4,4,3]]){
  ck("edge:"+phase+":inlet",main.includes("obtain ⟨c"+phase+",_c"+phase+"_actual,e"+phase+"⟩"));
  ck("edge:"+phase+":phase-depth",main.includes(phase+" (by decide) "+depth+" (by decide)"));
  ck("edge:"+phase+":bit",main.includes("have c"+phase+"b : c"+phase+".val≤1 := Nat.le_of_lt_succ c"+phase+".isLt"));
  ck("edge:"+phase+":exact-step",main.includes("(step "+phase+" "));
  ck("edge:"+phase+":target-depth",main.includes(").take "+nextDepth+" at e"+phase));
 }
 for(const t of ["[11,9,8,1+c0.val]","[3,9,17,2+2*c0.val+c1.val]","[9,13,7,10+2*c0.val+c1.val]","[0,7,16,4*c0.val+2*c1.val+c3.val]","[7,14,7+4*c0.val+2*c1.val+c3.val]","have upper : 7+4*c0.val+2*c1.val+c3.val≤14","have lower := caps_phase5_fourteen_third_lower width rows hc base hb","have fourteen : 7+4*c0.val+2*c1.val+c3.val=14","[7,14,14]","Terminal0SixElevenFourteen.caps_phase5_71414_excluded"])ck("chain:"+t,main.includes(t));
 const names=["step0_173611","step1_1198","step2_3917","step3_9137","step4_0715"];
 for(let i=0;i<5;i++){
  const r=called(names[i]),old=input.historical_step_records.find(x=>x.name===names[i]);
  ck("step:"+i+":current-source",r.source.git_blob==="59bf5f2e007ea3785021365aca98f9ef288e16c7");
  ck("step:"+i+":unchanged-type",r.type+r.separator===old.type+old.separator);
  ck("step:"+i+":explicit-reuse",own("nine_step"+i).body.includes(names[i]));
 }
 ck("lower:exact-source",called("caps_phase5_fourteen_third_lower").source.git_blob==="af503abace3e5a15770bfea2957b48055e139605");
 ck("lower:width3",called("caps_phase5_fourteen_third_lower").type.includes("(hw : 3≤width)"));
 ck("obstruction:exact-source",called("caps_phase5_71414_excluded").source.git_blob==="2320faf96e0da3b7914cbf6ead820a7b02231b71");
 ck("obstruction:exact-row",called("caps_phase5_71414_excluded").type.includes("(rows.getD (base+5) []).take 3=[7,14,14]"));
 ck("forward:actual-carry",called("caps_forward_prefix").type.includes("c.val = (norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2"));
 ck("forward:official-source",called("caps_forward_prefix").source.git_blob==="833866648ac7576893da7d2960736e2f97e4bd41");
 ck("argument:six-rows",input.argument.tracked_rows.length===6&&input.argument.width_lower_bound===5&&input.argument.same_caps===true);
 ck("argument:no-evaluation",Object.values(input.argument.new_actions).every(x=>x===0));
 ck("status:uninvoked",api.status==="SOURCE_ONLY_NOT_INVOKED"&&input.argument.status==="SOURCE_ONLY_NOT_INVOKED");
 const expected=publicNames.map(x=>"W20ScalarT240.Terminal0SixElevenNine."+x);
 ck("prints:exact",eq(api.prints.map(p=>p.qualified_name),expected));
 return {schema:"P196_EARLY_NINE_AUTHOR_COMPARISON_V1",status:checks.every(c=>c.pass)?"PASS":"BLOCKED",checks,summary:{total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length},new_actions:{compiler:0,predicate:0,query:0},qualification:"Static literal/API/source checks only. No Lean proof evaluation and no new native acceptance."};
}
