function inspectLate53Sources(files,data,extract,pin) {
 const checks=[],records=[],parts=[];
 const check=(name,ok,detail={})=>{checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);};
 const ds=new Map();
 for(const f of files){
  check("source pin "+f.module,JSON.stringify(pin(f.text))===JSON.stringify(f.pin),f.pin);
  check("source status "+f.module,f.status==="NOT_INVOKED");
  check("no proof escape "+f.module,!/\b(sorry|admit|native_decide|unsafe)\b/.test(f.text));
  const decls=extract(f.text);ds.set(f.module.split(".").at(-1),decls);
  records.push({module:f.module,source:f.pin,declarations:decls});
 }
 function flatten(text){
  let at=0;
  const ws=()=>{while(at<text.length&&/\s/.test(text[at]))at++;};
  function parse(){
   ws();if(text.slice(at,at+6)===".empty"){at+=6;return [];}
   check("tree node",text.slice(at,at+6)==="(.node",{at});at+=6;
   const l=parse();ws();const end=text.indexOf("]",at);
   check("tree literal",text[at]==="["&&end>=at,{at});
   const q=JSON.parse(text.slice(at,end+1));at=end+1;
   const r=parse();ws();check("tree close",text[at]===")",{at});at++;
   return l.concat([q],r);
  }
  const rows=parse();ws();check("tree complete",at===text.length);return rows;
 }
 const defs=ds.get("Terminal53LateCarryMaskData");
 const full=data.modes.find(m=>m.mode==="clock_one_three");
 for(const st of data.source_stages){
  const td=defs.find(x=>x.name==="tree"+st.phase);
  check("tree declaration "+st.phase,!!td);
  check("all saved rows "+st.phase,JSON.stringify(flatten(td.body))===JSON.stringify(st.states),{rows:st.states.length});
  if(st.phase===65)continue;
  const md=defs.find(x=>x.name==="mask"+st.phase);
  const level=full.levels.find(l=>l.phase===st.phase);
  const expected=level.pairs.map(([i,c,d])=>st.states[i].concat([c,d]));
  check("all saved pairs "+st.phase,JSON.stringify(JSON.parse(md.body))===JSON.stringify(expected),{pairs:expected.length});
  const step=ds.get("Terminal53LateCarryMaskStep"+st.phase);
  const ps=step.filter(x=>x.name.startsWith("rowPart"+st.phase+"_")).map(x=>({phase:st.phase,part:Number(x.name.split("_").at(-1)),rows:JSON.parse(x.body),declaration:x.full_pin}));
  check("partition order "+st.phase,ps.every((p,i)=>p.part===i));
  check("partition bound "+st.phase,ps.every(p=>p.rows.length>0&&p.rows.length<=8));
  check("complete partition "+st.phase,JSON.stringify(ps.flatMap(p=>p.rows))===JSON.stringify(st.states));
  parts.push(...ps);
  const kernels=step.filter(x=>x.kind==="theorem"&&x.name.includes("_part"));
  check("two kernels per partition "+st.phase,kernels.length===2*ps.length);
  for(const k of kernels)check("exact finite body "+k.name,k.body==="by\n  unfold "+(k.name.startsWith("forward")?"treeStepClaim":st.phase===64?"finalClaim":"backwardClaim")+"\n  decide +kernel",k.body_pin);
  check("public forward "+st.phase,step.some(x=>x.name==="forward"+st.phase));
  check("public backward "+st.phase,step.some(x=>x.name==="backward"+st.phase));
 }
 const actual=ds.get("Terminal53LateCarryMaskActual").find(x=>x.name==="caps_late53_carry_pair_mask");
 check("actual width4",actual.type.includes("(hw4 : 4≤width)"));
 check("actual original bases",actual.type.includes("hb : b=0 ∨ b=80 ∨ b=160"));
 check("actual carries53/54",actual.type.includes("highCarry (b+53)")&&actual.type.includes("highCarry (b+54)"));
 check("explicit middle profiles",actual.type.includes("(h55 :")&&actual.type.includes("(h56 :")&&actual.type.includes("(h57 :"));
 const late=ds.get("TwoStepCarryTaggedLateTransport");
 check("one added late theorem",late.length===1);
 check("late bound77",late[0].type.includes("(hs : s≤77)"));
 check("two exact extended edge calls",(late[0].body.match(/ActualPrefixLateForward.caps_window_partial_edge78/g)||[]).length===2);
 check("pending checker reused",late[0].type.includes("hstep : twoStepClaim"));
 return {schema:"p196-late53-source-static-comparison-v1",status:"STATIC_SOURCE_DATA_CHECKS_NOT_KERNEL_VERIFICATION",
  checks,failed_checks:0,records,parts,source_count:files.length,
  full_declaration_count:records.reduce((n,r)=>n+r.declarations.length,0),
  transition_model_calls:0,filter_replays:0,Lean_invocations:0};
}