function verifyNative61AuditNameAmendment(A,pinOf) {
 const checks=[],findings=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clone=a=>JSON.parse(JSON.stringify(a)),fmt=a=>JSON.stringify(a,null,2)+"\n";
 const ck=(label,ok,detail=null)=>{const r={label,ok:!!ok};if(detail!==null)r.detail=detail;checks.push(r);if(!ok)findings.push(r);};
 const get=(o,p)=>p.reduce((v,k)=>v[k],o),put=(o,p,v)=>{p.slice(0,-1).reduce((v,k)=>v[k],o)[p.at(-1)]=v;};
 const diff=(a,b,p=[])=>{if(eq(a,b))return[];if(a===null||b===null||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)!==Array.isArray(b))return[p];return [...new Set([...Object.keys(a),...Object.keys(b)])].flatMap(k=>diff(a[k],b[k],p.concat(Array.isArray(a)?Number(k):k)));};
 const roles={bundle:["source_bundle","fixed_bundle"],inventory:["old_inventory_for_label_fix","fixed_inventory"],admission:["old_admission_for_label_fix","fixed_admission"],selection:["selection","fixed_selection"]},inv=A.audit_fix_inverse.object;
 ck("exact_four_roles",eq(inv.artifacts.map(x=>x.role),Object.keys(roles)));
 ck("exact_two_audit_positions",eq(inv.changes.map(x=>[x.index,x.audit_index]),[[64,0],[72,0]]));
 ck("zero_source_parser_limit_execution_changes",["source_mutations","source_invocations","parser_changes","limits_changes","ref_mutations"].every(k=>inv[k]===0));
 for(const r of inv.artifacts){
  const [bk,ak]=roles[r.role],old=A[bk],cur=A[ak];
  ck(r.role+".before_pin",eq(pinOf(old.raw),r.before));ck(r.role+".after_pin",eq(pinOf(cur.raw),r.after));ck(r.role+".readbacks",old.readback===true&&cur.readback===true);
  const x=clone(old.object);for(const [i,o]of r.operations.entries()){ck(r.role+".forward_value."+i,eq(get(x,o.path),o.before));put(x,o.path,o.after);}ck(r.role+".whole_forward",fmt(x)===cur.raw);
  const y=clone(cur.object);for(const [i,o]of [...r.operations].reverse().entries()){ck(r.role+".reverse_value."+i,eq(get(y,o.path),o.after));put(y,o.path,o.before);}ck(r.role+".whole_reverse",fmt(y)===old.raw);
  ck(r.role+".only_declared_paths",eq(diff(old.object,cur.object).map(JSON.stringify).sort(),r.operations.map(o=>JSON.stringify(o.path)).sort()));
 }
 const oldB=A.source_bundle.object,newB=A.fixed_bundle.object,oldS=A.selection.object,newS=A.fixed_selection.object,newI=A.fixed_inventory.object,newD=A.fixed_admission.object;
 ck("source_count_76",newB.sources.length===76&&newB.source_count===76&&newS.subjects.length===76&&newI.subjects.length===76);
 ck("audit_count_545",newS.subjects.reduce((n,s)=>n+s.audits.length,0)===545&&newB.ordered_audits===545);
 ck("source_bytes_1065051",newB.sources.reduce((n,s)=>n+s.source.bytes,0)===1065051);
 ck("counts_unchanged",eq(oldS.counts,newS.counts));ck("full_closure_unchanged",eq(A.old_inventory_for_label_fix.object.closure,newI.closure));
 ck("partitions_7_50_19",eq(newS.subjects.reduce((v,s)=>(v[s.partition]=(v[s.partition]||0)+1,v),{}),{measured_repair:7,unchanged_uninvoked:50,new_math:19}));
 const scan=[];
 for(let i=0;i<76;i++){
  const o=oldB.sources[i],n=newB.sources[i],s=newS.subjects[i],v=newI.subjects[i];
  ck("source."+i+".whole_bytes_unchanged",o.full_source===n.full_source);ck("source."+i+".identity",eq(pinOf(n.full_source),n.source));
  for(const k of ["module","relative_source","source","imports"]){ck("source."+i+"."+k+"_unchanged",eq(o[k],n[k]));ck("source."+i+"."+k+"_selection",eq(n[k],s[k]));}
  for(const k of ["module","relative_source","source","imports","audits","options","literal_ordered_audits","partition","status"])ck("subject."+i+"."+k+"_inventory",eq(s[k],v[k]));
  const no=clone(oldS.subjects[i]),nn=clone(s);delete no.audits;delete nn.audits;ck("subject."+i+".all_other_fields_exact",eq(no,nn));
  const expected=clone(o.audits);if(i===64||i===72)expected[0]="_private."+n.module+".0."+o.audits[0];
  ck("source."+i+".expected_audits",eq(n.audits,expected)&&eq(s.audits,expected));
  const commands=n.full_source.split("\n").filter(x=>/^#print axioms /.test(x));ck("source."+i+".literal_commands_exact",eq(commands,s.literal_ordered_audits));
  const priv=[...n.full_source.matchAll(/^private\s+(?:theorem|lemma|def|abbrev)\s+([A-Za-z0-9_'.]+)/gm)].map(m=>m[1]);
  for(const c of commands){const name=c.slice("#print axioms ".length).trim();if(priv.includes(name))scan.push({index:i,module:n.module,name,expected:n.audits[commands.indexOf(c)]});}
 }
 ck("only_two_private_audits",eq(scan.map(x=>[x.index,x.name]),[[64,"image_value"],[72,"image_value"]]));
 for(const c of inv.changes){const s=newB.sources[c.index];ck("naming."+c.index+".private_declaration",/^private theorem image_value\b/m.test(s.full_source));ck("naming."+c.index+".exact_name",s.audits[0]===c.expected_printed_name&&c.expected_printed_name==="_private."+s.module+".0."+c.old_display_name);ck("naming."+c.index+".source_pin",eq(s.source,c.source));}
 ck("official_private_prefix",A.lean419_private_name.raw.includes("Name.mkNum (privateHeader ++ mainModule) 0 ++ n"));
 ck("official_resolved_axiom_output",A.lean419_print.raw.includes("let axioms ← collectAxioms constName")&&A.lean419_print.raw.includes("logInfo m!\"'{constName}' depends on axioms:"));
 ck("stock1_name_observation",A.stock1_stdout.raw.includes("'_private.")&&A.stock1_stdout.raw.includes(".0."));
 for(const [label,x,y]of [["selection_inventory",newS.candidate_inventory,A.fixed_inventory.pin],["selection_admission",newS.source_selection_authority,A.fixed_admission.pin],["inventory_bundle",newI.source_bundle,A.fixed_bundle.pin],["admission_inventory",newD.inventory,A.fixed_inventory.pin],["admission_bundle",newD.sources,A.fixed_bundle.pin]])ck(label,eq(x,y));
 const approval=A.renewed_source_approval.object;
 for(const[k,n]of[["selection","fixed_selection"],["inventory","fixed_inventory"],["admission","fixed_admission"],["source_bundle","fixed_bundle"]])ck("root_renewal."+k,eq(approval[k],A[n].pin));
 ck("root_execution_not_authorized",approval.execution_authorized===false);
 return{schema:"P196_NATIVE61_TWO_PRIVATE_AUDIT_METADATA_INDEPENDENT_CHECKS_V1",status:findings.length?"OPEN_FINDINGS":"CLOSED_INTAKE_AMENDMENT_FINAL_CONTROL_REBIND_PENDING",checks_count:checks.length,findings_count:findings.length,checks,findings,private_audit_scan:scan,scope:"Static complete byte, metadata, source-identity and printed-name comparison only. No source, Lean, provider, controller, native or certificate execution; no activation."};
}
