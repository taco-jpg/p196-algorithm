function checkSource272Repair(I,H){
  const checks=[],record=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
  const orig=I.original,current=I.current,D=JSON.parse(I.delta);
  function declarations(s){
    const starts=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)];
    return starts.map((m,i)=>{
      let end=starts[i+1]?.index??s.length;
      const q=s.indexOf("\n#check ",m.index);if(q>=0&&q<end)end=q;
      const text=s.slice(m.index,end),sep=text.indexOf(" :=");
      return {name:m[1],text,header:text.slice(0,sep+3),body:text.slice(sep+3)};
    });
  }
  const O=declarations(orig),N=declarations(current),NM=Object.fromEntries(N.map(x=>[x.name,x]));
  const changed=["twelve_q_support","thirteen_q_support","twelve_rows","thirteen_rows"];
  for(const old of O){
    const n=NM[old.name];
    record("header."+old.name,!!n&&old.header===n.header,H.fingerprint(old.header));
    if(!changed.includes(old.name))record("body."+old.name,!!n&&old.body===n.body,H.fingerprint(old.body));
  }
  const added=N.filter(x=>!O.some(o=>o.name===x.name)).map(x=>x.name);
  record("added.exact_four_nat_case_helpers",JSON.stringify(added)===JSON.stringify(["repair_digit_cases","repair_bit_cases","repair_nine_fourteen_cases","repair_twelve_fourteen_cases"]),added);
  const patch=(s,inverse)=>{
    for(const e of inverse?[...D.edit_groups].reverse():D.edit_groups){
      const a=inverse?e.after:e.before,b=inverse?e.before:e.after;
      if(s.split(a).length-1!==1)throw new Error("Nonunique delta "+e.label);
      s=s.replace(a,b);
    }
    return s;
  };
  record("delta.five_groups",D.edit_groups.length===5,5);
  record("delta.whole_forward",patch(orig,false)===current,H.fingerprint(current));
  record("delta.whole_inverse",patch(current,true)===orig,H.fingerprint(orig));
  record("audit.exact_whole",JSON.stringify(H.fingerprint(I.audit))===JSON.stringify(D.unchanged_audit),H.fingerprint(I.audit));
  record("prefix.imports_namespaces_resources",orig.slice(0,orig.indexOf("private theorem"))===current.slice(0,current.indexOf("private theorem")),"Exact prefix, including8M heartbeats and recursion2048");
  const commands=s=>s.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
  record("commands.exact_source",JSON.stringify(commands(orig))===JSON.stringify(commands(current)),commands(current));
  record("source.no_new_admission_escape",!/\b(?:sorry|admit|native_decide)\b|^axiom /m.test(current),"No unproved proof or native_decide shortcut");
  const nums=name=>[...NM[name].header.matchAll(/(?:q|a|u)=(\d+)/g)].map(x=>Number(x[1]));
  record("cases.complete_digit_bound",JSON.stringify(nums("repair_digit_cases"))===JSON.stringify(Array.from({length:19},(_,i)=>i)),nums("repair_digit_cases"));
  record("cases.complete_bit_bound",JSON.stringify(nums("repair_bit_cases"))==="[0,1]",nums("repair_bit_cases"));
  record("cases.complete_six_u_values",JSON.stringify(nums("repair_nine_fourteen_cases"))==="[9,10,11,12,13,14]",nums("repair_nine_fourteen_cases"));
  record("cases.complete_three_u_values",JSON.stringify(nums("repair_twelve_fourteen_cases"))==="[12,13,14]",nums("repair_twelve_fourteen_cases"));
  for(const name of changed){
    const p=NM[name].body;
    const isQ=name.endsWith("_q_support");
    const order=isQ?["repair_digit_cases","repair_bit_cases","at _row","cases _row","omega"]:
      name==="twelve_rows"?["repair_nine_fourteen_cases","repair_bit_cases a","repair_bit_cases b","repair_bit_cases c","at _tRow","cases _tRow","at _rRow","cases _rRow","at _qRow","cases _qRow","omega"]:
      ["repair_twelve_fourteen_cases","repair_bit_cases a","repair_bit_cases b","repair_bit_cases c","at tRow","cases tRow","at rRow","cases rRow","at qRow","cases qRow","omega"];
    const indices=order.map(x=>p.indexOf(x));
    record("proof.order."+name,indices.every((x,i)=>x>=0&&(i===0||x>indices[i-1])),order);
    record("proof.one_residual_omega."+name,(p.match(/\bomega\b/g)||[]).length===1,"Bound splitting occurs in isolated Nat lemmas");
  }
  const old13=O.find(x=>x.name==="thirteen_rows").body,new13=NM.thirteen_rows.body;
  record("thirteen.existing_scalar_nines_branch_exact",old13.slice(0,old13.indexOf("  · have alternatives"))===new13.slice(0,new13.indexOf("  · rcases repair_twelve")),"Existing accepted223 copied scalar invocation and nines result are unchanged");
  record("old_private_proofs_only_four",O.filter(o=>o.body!==NM[o.name].body).map(x=>x.name).join("|")===changed.join("|"),changed);
  return {schema:"p196-source272repair01-current-preservation-comparisons-v1",count:checks.length,all_pass:checks.every(x=>x.pass),unique_ids:new Set(checks.map(x=>x.id)).size===checks.length,original_declarations:O.length,current_declarations:N.length,checks,qualification:"Fresh current repair preservation checks only; no original122/135 source suite or Lean/native/provider execution."};
}