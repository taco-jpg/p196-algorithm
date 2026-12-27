function checkMassRelaxationPacket(api, files, input, result, invocation, H) {
 const checks=[];
 const check=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
 const samePin=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const byModule=new Map(files.map(f=>[f.module,f]));
 for(const f of files){
   const entry=api.source_map.find(x=>x.module===f.module);
   check("whole-source-"+f.module,samePin(H.pin(f.text),f.pin)&&samePin(f.pin,entry),f.pin);
 }
 for(const [kind,rs]of [["own",api.own],["called",api.called]])for(const r of rs){
   const key=kind+":"+r.qualified_name,source=byModule.get(r.module),bytes=H.utf8(source.text);
   check(key+":reconstruction",r.type+r.separator+r.body===r.full,r.full_pin);
   check(key+":full-pin",samePin(H.pin(r.full),r.full_pin),r.full_pin);
   check(key+":type-pin",samePin(H.pin(r.type),r.type_pin),r.type_pin);
   check(key+":body-pin",samePin(H.pin(r.body),r.body_pin),r.body_pin);
   const extracted=bytes.slice(r.span.start_byte,r.span.end_byte),wanted=H.utf8(r.full);
   check(key+":span",extracted.length===wanted.length&&extracted.every((b,i)=>b===wanted[i]),r.span);
   check(key+":source-map",r.source_file===source.path&&samePin(r.source,source.pin),r.source_file);
 }
 const source=byModule.get(api.subject.module).text;
 const literal=name=>JSON.parse(source.match(new RegExp("^def "+name+" : List Nat := (\\[[^\\n]+\\])$","m"))[1]);
 check("residues-exact-retained-root0",JSON.stringify(literal("residues"))===JSON.stringify(input.retained_root0_track.slice(0,240)),input.source_export);
 check("carry-table-exact-one-construction",JSON.stringify(literal("carryTable"))===JSON.stringify(result.carry_table),api.integer_result);
 check("own-count",api.own.length===24,api.own.length);
 check("retained-count",api.called.length===34,api.called.length);
 check("complete-source-count",files.length===8,files.length);
 check("exact-two-imports",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify(["import P196.W20ScalarT240.CycleMass","import P196.W20ScalarT240.ChargeQuotient"]),source.match(/^import .+$/gm));
 check("print-selectors",JSON.stringify([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(api.counts.prints)&&api.counts.prints.length===7,api.counts.prints);
 check("no-proof-shortcut",!/^\s*(?:axiom|unsafe)\b|\bsorry\b|\badmit\b|\bnative_decide\b/m.test(source),true);
 const bounded=api.own.find(r=>r.name==="bounded_split");
 check("return-type-lets-kept",bounded.type.includes("let p :=")&&bounded.type.includes("let e :=")&&bounded.type.includes("let o :=")&&bounded.body.startsWith(" by"),bounded.type_pin);
 const local=api.own.find(r=>r.name==="witness_local");
 check("actual-fixed-ledger-direction",local.type.includes("massAt (t + 1) + massDebit t + 9 * carryAt t")&&local.type.includes("2 * massAt t + massCredit t"),local.type_pin);
 const ports=api.own.find(r=>r.name==="witness_binary_port_ledgers");
 check("all-binary-port-triples",ports.type.includes("(l c h : Fin 2)")&&ports.type.includes("U + c.val + 9 * lowCarryAt t = massAt t + l.val")&&ports.type.includes("V + h.val + 9 * highCarryAt t = massAt t + c.val"),ports.type_pin);
 check("port-exit-count-bounds",ports.type.includes("width - 1 + c.val")&&ports.type.includes("width - 1 + h.val"),ports.type_pin);
 const actual=api.own.find(r=>r.name==="caps_carry_mass_bound");
 check("actual-same-row-carry-bound",actual.type.includes("capsB width rows = true")&&actual.type.includes("edgeCarryMass t (rows.getD t []) ≤ 2 * width")&&actual.body.includes("leftLow_le_one t (cut t)")&&actual.body.includes("scalarCarry_le_one t"),actual.full_pin);
 const exists=api.own.find(r=>r.name==="scalar_relaxation_exists"),unbounded=api.own.find(r=>r.name==="scalar_relaxation_unbounded");
 check("all-widths-at-least23",exists.type.includes("(hw : 23 ≤ width)")&&exists.type.includes("BoundedMassLedger width"),exists.type_pin);
 check("unbounded-relaxation-only",unbounded.type.includes("BoundedMassLedger width")&&!unbounded.type.includes("capsB"),unbounded.type_pin);
 check("source-explicit-no-realization",source.includes("It deliberately omits existence of a common coefficient word or temporal edge."),true);
 check("single-new-integer-construction",invocation.count===1,invocation);
 check("integer-result-complete",result.status==="EXACT_SCALAR_RELAXATION_FEASIBLE_NOT_CAPS"&&result.checks===3123&&result.failures===0&&result.rows.length===240, {status:result.status,checks:result.checks,rows:result.rows.length});
 check("zero-physical-native",result.physical_evaluations===0&&api.physical_evaluations===0&&api.native_invocations===0,true);
 return {schema:"p196-cycle-mass-relaxation-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"SOURCE_STATIC_BLOCKED",checks:checks.length,failures:checks.filter(x=>!x.pass).length,records:checks,subject:api.subject,physical_evaluations:0,native_invocations:0};
}
