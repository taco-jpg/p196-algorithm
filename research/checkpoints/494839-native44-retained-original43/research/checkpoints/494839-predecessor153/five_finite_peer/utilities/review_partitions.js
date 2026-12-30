function reviewNegativePartitions(data,inventory,trees,H) {
 const ck={},C=(k,v,d)=>{if(!v)throw Error(k+":"+JSON.stringify(d));ck[k]=(ck[k]||0)+1;},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const P="P196.W20ScalarT240.Terminal22PersistentColumnFiveCut",O="P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumn",N="Terminal22TenOneEightEighteenNextColumn";
 const rec=name=>{C("declaration_present",!!inventory.byName[name],name);return inventory.byName[name];};
 const exact=(name,type,body)=>{const d=rec(name);C("whole_type",d.type===type,name);C("whole_body",d.body===body,name);return d;};
 const partitions=[],publicAPI=[],phaseReports=[];
 for(let s=22;s<45;s++){
  const all=trees.ordered[s],n=Math.ceil(all.length/32),names=[],proofs=[],imports=[];
  for(let i=0;i<n;i++){
   const suffix=String(i).padStart(3,"0"),rn="rows"+s+"_"+suffix,pn="part"+s+"_"+suffix,rd=rec(rn),expected=all.slice(i*32,(i+1)*32);
   names.push(rn);proofs.push(pn);C("row_definition_type",rd.type==="def "+rn+" : List (List Nat)",rn);
   const actual=JSON.parse(rd.body);C("exact_saved_slice",eq(actual,expected),rn);C("part_max32",0<actual.length&&actual.length<=32,rn);
   const pd=exact(pn,"theorem "+pn+" : pairTreeStepClaim "+s+" "+rn+" "+N+".pTree"+(s+1)+" nTree"+(s+1)+" ("+N+".extendedGuard "+(s+1)+")","by\n  unfold pairTreeStepClaim\n  decide +kernel");
   const group=P+"Parts"+s+"_"+String(Math.floor(i/8)).padStart(2,"0"),file=inventory.records.find(f=>f.module===group);
   C("matching_group_module",rd.module===group&&pd.module===group,pn);
   C("complete_group_imports",eq(file.imports,[P+"Tree"+(s+1),O+"Tree"+(s+1),O+"Guards"]),pn);
   C("group_only_row_and_proof_pairs",file.declarations.length<=16&&file.declarations.every(d=>d.name.startsWith("rows"+s+"_")||d.name.startsWith("part"+s+"_")),pn);
   if(i%8===0)imports.push(group);
   partitions.push({phase:s,index:i,start:i*32,count:actual.length,module:group,rows_declaration:rd.full_pin,proof_declaration:pd.full_pin,complete_rows_pin:H.pin(JSON.stringify(actual))});
  }
  exact("partition"+s,"theorem partition"+s+" : nAt"+s+"="+names.join(" ++ "),"by\n  decide +kernel");
  const body="by\n  intro c\n  rewrite [partition"+s+"]\n"+(n===1?"  exact "+proofs[0]+" c":"  simp only [List.all_append, Bool.and_eq_true]\n  exact ⟨"+proofs.map(p=>p+" c").join(",")+"⟩");
  const step=exact("newStep"+s,"theorem newStep"+s+" : pairTreeStepClaim "+s+" nAt"+s+" "+N+".pTree"+(s+1)+" nTree"+(s+1)+" ("+N+".extendedGuard "+(s+1)+")",body);
  C("step_module_exact",step.module===P+"Step"+s,s);C("step_imports_exact",eq(inventory.records.find(f=>f.module===step.module).imports,[P+"Tree"+s,...imports]),s);
  const combined=names.flatMap(n=>JSON.parse(rec(n).body));C("whole_partition_union",eq(combined,all),s);
  publicAPI.push(step);phaseReports.push({phase:s,rows:all.length,parts:n,groups:imports.length,whole_source_rows_pin:H.pin(JSON.stringify(combined)),partition:rec("partition"+s).full_pin,newStep:step.full_pin});
 }
 const seeds=exact("seedRows","def seedRows : List (List Nat)",JSON.stringify(data.seeds.map(s=>s.row)));
 const seed=exact("seed","def seed (i : Fin 5) : List Nat","seedRows.getD i.val []");
 const cover=exact("seed_extension_mem","theorem seed_extension_mem : ∀ i : Fin 5, ∀ x : Fin 19, seed i ++ [x.val] ∈ nAt22","by\n  decide +kernel");
 publicAPI.push(seeds,seed,cover);
 const rows=new Set(trees.ordered[22].map(q=>JSON.stringify(q)));
 for(const r of data.seeds)for(let x=0;x<19;x++)C("all95_seeds_covered",rows.has(JSON.stringify(r.row.concat([x]))));
 C("seed_only_tree22_import",eq(inventory.records.find(f=>f.module===P+"Seeds").imports,[P+"Tree22"]));
 publicAPI.push(exact("empty45","theorem empty45 : nAt45=[]","by\n  rfl"));
 C("aggregate_imports_exact",eq(inventory.records.find(f=>f.module===P+"Finite").imports,[O+"Finite",P+"Seeds",...Array.from({length:23},(_,i)=>P+"Step"+(i+22))]));
 C("parts507",partitions.length===507);C("groups74",phaseReports.reduce((n,p)=>n+p.groups,0)===74);
 return{schema:"P196.negative123.complete-partition-proof-review.v1",status:"PASS_ALL_TYPES_BODIES_GUARDS_PARTITIONS",checks:ck,total_checks:Object.values(ck).reduce((a,b)=>a+b,0),partitions,phaseReports,publicAPI,subject_invocations:0,generator_invocations:0,kernel_invocations:0};
}