function validateSixteenPump(data, source, audit, templateSource) {
  const checks=[];
  function check(name,ok){checks.push({name,passed:!!ok});if(!ok)throw new Error(name);}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),nat=x=>Number.isInteger(x)&&x>=0;
  function decode(h,c){return {overflow:h,low:Math.floor((c%4)/2),high:c%2,delay:Math.floor((c%64)/4)-1,started:c>=64};}
  function transition(s,x,t,y){
    return nat(x)&&x<=18&&(s.started||x>0)&&t.high<=1&&
      Math.floor((x+t.high)/10)===s.high&&t.overflow===s.overflow&&
      t.low===Math.floor((x+s.low)/10)&&
      t.delay===(s.overflow===0?-1:(x+t.high)%10)&&t.started===true&&
      (x+s.low)%10+(s.overflow===0?(x+t.high)%10:Math.max(s.delay,0))===y;
  }
  function leanDecl(name){const a=source.indexOf("def "+name+" "),b=source.indexOf("\n\n",a);if(a<0||b<a)throw Error("declaration "+name);return source.slice(a,b);}
  function leanPairs(name){const d=leanDecl(name),raw=d.slice(d.indexOf(":=")+2).trim();return JSON.parse(raw.replace(/\((\[[^\]]*\]),(\[[^\]]*\])\)/g,"[$1,$2]"));}
  function segment(src,name,next){const a=src.indexOf("private theorem "+name),b=src.indexOf(next,a);if(a<0||b<a)throw Error(name);return src.slice(a,b);}
  check("sixteen exact growth bits",eq(data.growth,[0,0,0,1,1,0,0,0,1,0,0,0,1,1,0,0]));
  check("selected41/32/12 dimensions",data.prefix.length===41&&data.cycle.length===32&&data.suffix.length===12);
  check("base51 period32 zero counts",data.baseM===51&&data.period===32&&data.prefixZeroCount===39&&data.suffixZeroCount===12);
  check("same original initial states",eq(data.prefix[0].before,data.growth.map(h=>h===0?0:9)));
  const prefixEnd=data.prefix.at(-1).after,pump=data.cycle[0].before,terminal=data.suffix.at(-1).after;
  check("whole prefix cycle joint",eq(prefixEnd,pump));
  check("whole closed cycle",eq(data.cycle.at(-1).after,pump));
  check("whole cycle suffix joint",eq(data.suffix[0].before,pump));
  let points=0;
  for(const name of ["prefix","cycle","suffix"]){
    const rows=data[name];
    check("complete Lean "+name+" literal arrays",eq(leanPairs(name+"Data"),rows.map(e=>[e.inputs,e.after])));
    for(let i=0;i<rows.length;i++){
      const e=rows[i];check(name+" dimensions "+i,e.inputs.length===16&&e.before.length===16&&e.after.length===16);
      check(name+" all codes natural "+i,[...e.before,...e.after].every(nat));
      if(i)check(name+" same state at join "+i,eq(rows[i-1].after,e.before));
      let y=name==="prefix"&&i<2?11:0;
      for(let r=0;r<16;r++){
        check(name+" original Transition/emit "+i+":"+r,transition(decode(data.growth[r],e.before[r]),e.inputs[r],decode(data.growth[r],e.after[r]),y));
        y=e.inputs[r];points++;
      }
    }
  }
  check("1360 original row points",points===1360);
  check("growth literal",source.includes("def growth : List Nat := "+JSON.stringify(data.growth)));
  check("initialStates literal",source.includes("def initialStates : List State := ["+data.growth.map(h=>"initial "+h).join(",")+"]"));
  check("same pump literal",source.includes("def pumpState : List State := decode "+JSON.stringify(pump)));
  check("same terminal literal",source.includes("def endState : List State := decode "+JSON.stringify(terminal)));
  check("own sixteen-row decode and prefix maps",(source.match(/\(List\.range 16\)\.map/g)||[]).length===2&&!source.includes("(List.range 15)"));
  const centreChain=[data.centreChain[0]];
  for(let row=15;row>=0;row--){
    const s=decode(data.growth[row],terminal[row]);let c=s.low;const digits=[];
    for(const x of centreChain.at(-1)){digits.push((x+c)%10);c=Math.floor((x+c)/10);}
    check("centre exit carry "+row,c===s.high);
    if(s.overflow===1)digits.push(Math.max(s.delay,0));
    const folded=digits.map((x,i)=>x+digits[digits.length-1-i]);
    centreChain.push(folded);
    check("whole centre row "+row,eq(folded,data.centreChain[16-row]));
  }
  check("whole supplied centre cascade",eq(centreChain,data.centreChain));
  check("oldest centre pair",eq(centreChain[0],[7,7]));
  check("new first centre join",eq(centreChain[1],[14,14]));
  check("current binary seven-centre",eq(centreChain.at(-1),[11,11,11,0,11,11,11]));
  check("centre lengths track exact growth",centreChain.every((w,i)=>i===0||w.length===centreChain[i-1].length+data.growth[16-i]));
  const triples=[[11,11,0],...Array.from({length:16},(_,r)=>data.prefix.slice(0,3).map(e=>e.inputs[r]))];
  for(let r=0;r<16;r++){
    const g=data.prefixTriples[r],code=triples[r+1].reduce((a,x)=>19*a+x,1);
    check("same supplied guard coordinates/code "+r,g.row===r&&eq(g.inputs,triples[r+1])&&g.code===code);
    check("saved rank-zero traversal endpoint "+r,g.rank===0&&g.path.at(-1)===code&&g.path[0]===10527);
  }
  const extra=JSON.stringify(triples.slice(10));
  check("exact appended seven guard triples",source.includes("BOddGapElevenNinePrefix.prefixes++"+extra));
  check("oldest fixed guard",eq(triples[16],[2,8,12])&&data.prefixTriples[15].code===7745);
  const helpers=["checkedRun_sound","run_append","zero_replicate_add"];
  for(let i=0;i<helpers.length;i++){
    const next=i<2?"private theorem "+helpers[i+1]:"theorem finite_pump_certificate";
    check("retained exact helper "+helpers[i],segment(source,helpers[i],next)===segment(templateSource,helpers[i],next));
  }
  const names=["finite_pump_certificate","finite_centre_pump","guarded_finite_centre_pump"];
  const examples=[...audit.matchAll(/example([\s\S]*?)\s*:=/g)].map(m=>m[1]);
  const normalize=s=>s.replaceAll("Direct196Overflow.BOddGapElevenNinePrefix.","BOddGapElevenNinePrefix.").replace(/\s+/g," ").trim();
  const types=[];
  for(let i=0;i<names.length;i++){
    const a=source.indexOf("theorem "+names[i]),b=source.indexOf(":=",a),header=source.slice(a,b).trim(),type=header.slice(("theorem "+names[i]).length).trim();
    check("complete source/full audit type "+names[i],normalize(type)===normalize(examples[i]));
    check("qualified exact audit application "+names[i],audit.includes("Direct196Overflow.BOddGapElevenSixteenPump."+names[i]));
    check("qualified axiom print "+names[i],source.includes("#print axioms Direct196Overflow.BOddGapElevenSixteenPump."+names[i])&&audit.includes("#print axioms Direct196Overflow.BOddGapElevenSixteenPump."+names[i]));
    types.push({name:"Direct196Overflow.BOddGapElevenSixteenPump."+names[i],complete_source_header:header,complete_audit_proposition:examples[i].trim()});
  }
  check("exactly three complete audits",examples.length===3);
  check("sole exact generic import",source.split("\n").filter(s=>s.startsWith("import ")).join("\n")==="import P196.Direct196Overflow.BOddGapElevenNinePump");
  check("no unproved or native proof commands",!/(?:^|\n)\s*(?:axiom|opaque|unsafe|partial)\s|\bsorry\b|native_decide/.test(source));
  check("exact current word length formula",source.includes("[11,11]++List.replicate (51+32*k) 0")&&source.includes("51+32*k=39+(32*k+12)"));
  return {status:"SOURCE_ONLY_UNCOMPILED",passed:checks.length,failed:0,checks,original_transition_points:points,columns:85,prefix_columns:41,period:32,suffix_columns:12,centre_chain:centreChain,prefix_triples:triples,guard_check_scope:"Coordinates, base19 codes and saved rank-zero traversal endpoints are checked here. Original table membership is supplied by the authenticated parent computational packet and remains an authored kernel proposition in this uncompiled source; no independent table traversal is credited to this checker.",public_types:types,search_invocations:0,native_invocations:0};
}
