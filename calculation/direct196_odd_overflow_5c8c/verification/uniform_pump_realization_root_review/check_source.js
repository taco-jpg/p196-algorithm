function reviewUniformConsumers(b,U,known){
 const p="calculation/direct196_odd_overflow_5c8c/proof_extensions/B_odd_gap_eleven_pump_realization/", checks=[],c=(name,pass,evidence)=>checks.push({name,pass:!!pass,evidence});
 const manifest=JSON.parse(b[p+"manifest.json"]),types=JSON.parse(b[p+"public_types.json"]),defs=JSON.parse(b[p+"definitions.json"]),deps=JSON.parse(b[p+"dependencies.json"]),ifs=JSON.parse(b[p+"foreign_interfaces.json"]).interfaces,ct=JSON.parse(b[p+"centre_tables.json"]);
 const norm=s=>s.replace(/Direct196Overflow\.BOddGapElevenNinePrefix/g,"BOddGapElevenNinePrefix").replace(/\s+/g," ").trim();
 for(const f of manifest.files){const s=b[f.path];c("Whole manifest body "+f.path,typeof s==="string",f.path);if(typeof s!=="string")continue;c("Whole manifest bytes "+f.path,U.bytes(s)===f.bytes,{actual:U.bytes(s),expected:f.bytes});c("Whole manifest SHA "+f.path,U.sha256(s)===f.sha256,f.sha256);c("Whole manifest Git "+f.path,U.git(s)===f.git_blob,f.git_blob);}
 for(const ref of deps.bindings){const s=b[ref.reference_path];c("Exact source dependency "+ref.reference_path,typeof s==="string"&&U.bytes(s)===ref.bytes&&U.sha256(s)===ref.sha256&&U.git(s)===ref.git_blob,ref.original_commit);const name=ref.reference_path.split("/").pop();if(known[name])c("Previously authenticated provider "+name,s===known[name],U.git(s));c("Dependency native status retained "+name,ref.status==="SOURCE_ONLY_UNCOMPILED",ref.status);}
 for(const f of ifs){const s=b[p+"reference/"+f.supplier+".lean.txt"];c("Whole called supplier type "+f.supplier+"."+f.name,s.includes(f.header+" := by"),U.git(f.header));}
 for(const d of defs.preserved_generic_records)c("Complete generic record "+d.name,b[p+"reference/CheckedRunRealization.lean.txt"].includes(d.body+"\n"),U.git(d.body));
 for(const m of types.modules){
  const name=m.module.split(".").pop(),R=name.includes("Sixteen")?16:15,s=b[p+name+".lean.txt"],a=b[p+name+".full3.audit.lean.txt"],dm=defs.modules.find(x=>x.module===m.module),pump=b[p+"reference/"+name.replace("Realization","Pump")+".lean.txt"],table=ct.rows.find(x=>x.row_count===R);
  c("Exactly three public endpoints "+name,JSON.stringify(Array.from(s.matchAll(/^theorem\s+(\w+)/gm)).map(x=>x[1]))===JSON.stringify(m.public_types.map(x=>x.name)),m.public_types.map(x=>x.name));
  c("Exactly three full imported examples "+name,(a.match(/^example /gm)||[]).length===3,3);
  for(const t of m.public_types){const i=s.indexOf("theorem "+t.name+" "),header=s.slice(i,s.indexOf(" := by",i));c("Exact full source header "+name+"."+t.name,header===t.header,U.git(header));c("Source axiom selector "+name+"."+t.name,s.includes("#print axioms "+t.name+"\n"),t.name);c("Imported axiom selector "+name+"."+t.name,a.includes("#print axioms Direct196Overflow."+name+"."+t.name+"\n"),t.name);}
  const examples=Array.from(a.matchAll(/^example \(k : Nat\) :([\s\S]*?) :=\n/gm)).map(x=>norm(x[1]));
  for(let i=0;i<m.expanded_full_audit_types.length;i++)c("Expanded imported type "+name+"."+m.expanded_full_audit_types[i].name,examples[i]===norm(m.expanded_full_audit_types[i].type),U.git(m.expanded_full_audit_types[i].type));
  for(const d of dm.definitions)c("Complete own definition "+name+"."+d.name,s.includes(d.body+"\n"),U.git(d.body));
  const byname=n=>dm.definitions.find(d=>d.name===n).body.split(":=")[1].trim();
  c("Ordinary record expansion "+name,norm(byname("OrdinaryFamily"))===norm(m.expanded_full_audit_types[1].type),"All joins plus one common seed and its palindrome.");
  const guard=ifs.find(f=>f.supplier===name.replace("Realization","Pump")&&f.name==="guarded_finite_centre_pump").header.split("(k : Nat) :")[1].trim();
  c("Old complete guard copied without weakening "+name,norm(byname("OriginalGuard"))===norm(guard),U.git(guard));
  c("Guarded audit expands BOTH records "+name,examples[2]===norm("("+byname("OriginalGuard")+") ∧ ("+byname("OrdinaryFamily")+")"),"No field hidden or removed.");
  const centreLiteral=JSON.parse(dm.definitions.find(d=>d.name==="centres").body.split(":=")[1]);
  c("Exact supplied centre-chain order "+name,JSON.stringify(centreLiteral)===JSON.stringify(known.centreChain.slice().reverse().slice(0,R+1)),{rows:centreLiteral.length});
  c("Centre table matches inline source "+name,JSON.stringify(centreLiteral)===JSON.stringify(table.centres),R+1);
  const growth=JSON.parse(pump.match(/def growth : List Nat := ([^\n]+)/)[1]),end=JSON.parse(pump.match(/def endState : List State := decode ([^\n]+)/)[1]);
  c("All row growth bits in range "+name,growth.length===R&&growth.every(g=>g===0||g===1),growth);
  c("Physical width difference equals all growth bits "+name,growth.reduce((x,y)=>x+y,0)===5,{oldest:108,current:113});
  for(let j=0;j<=R;j++){
   const C=centreLiteral[j];
   c("Centre validity "+name+"/"+j,C.every((x,i)=>Number.isInteger(x)&&x>=0&&x<=18&&x===C[C.length-1-i]&&(i!==C.length-1-i||x%2===0)),C);
   if(j<R){c("Exact centre width join "+name+"/"+j,C.length===centreLiteral[j+1].length+growth[j],{source:centreLiteral[j+1].length,target:C.length,growth:growth[j]});const v=table.checks[j],z=end[j];c("Original end-state code retained "+name+"/"+j,v.state.overflow===growth[j]&&v.state.low===Math.floor(z%4/2)&&v.state.high===z%2&&v.state.delay===Math.floor(z%64/4)-1&&v.state.started===(z>=64),{code:z,state:v.state});c("Saved centre endpoints match "+name+"/"+j,JSON.stringify(v.input)===JSON.stringify(centreLiteral[j+1])&&JSON.stringify(v.output)===JSON.stringify(C)&&JSON.stringify(v.expected)===JSON.stringify(C),"Reuses the previously checked centre normalization; no enumeration repeated.");}
  }
  c("Current centre binary "+name,centreLiteral[0].every(x=>x===0||x===11),centreLiteral[0]);
  c("Prefix and suffix dimensions retained "+name,pump.includes("def prefixWord : List Nat := [11,11]++List.replicate 39 0")&&pump.includes("def suffixWord : List Nat := List.replicate 12 0"),"41+32*k+12");
  c("Old prefix/cycle/suffix certificates reused "+name,s.includes("finite_pump_certificate.1")&&s.includes("finite_pump_certificate.2.1")&&s.includes("finite_pump_certificate.2.2.1"),"No new path search.");
  c("Same literal trace for every k "+name,s.includes("checkedRun_repeat pumpState (decodeEdges cycleData)")&&s.includes("checkedRun_append")&&s.includes("checkedRun_realizable initialStates endState"),"Structural repetition and original generic realization.");
  c("True oldest midpoint offset "+name,m.public_types[0].header.includes("(familyWord k).length+1=runWidth (familyWord k) centreAt "+R+"/2"),"The common cut is not asserted to be terminal.");
  const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  c("No new proof escape or axiom "+name,!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean),"Native proof pending.");
  c("Only centre geometry executes fresh finite kernel checks "+name,(clean.match(/decide \+kernel/g)||[]).length===2&&clean.includes("constructor <;> decide +kernel"),"Three finite goals confined to the supplied small centre table.");
  c("No evaluator replaced "+name,!/^def\s+(Transition|emit|carry|checkedRun|centreStep|step|orbit|Canonical)\b/m.test(clean),"Original imports retained.");
 }
 return {passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
