function checkBridge79(source,api,refs,inventory,H) {
 const checks=[],add=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence?{evidence}: {})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinSame=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const bytesSame=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
 const text=source.text;
 add("own whole source identity",pinSame(H.pin(text),source.pin));
 add("exact source module",api.module==="P196.W20ScalarT240.LatePrefixBoundary");
 add("five own/four public/one private",api.own.length===5&&api.own.filter(r=>r.visibility==="public").length===4&&api.own.filter(r=>r.visibility==="private").length===1);
 add("twenty-one complete called records",api.called.length===21);
 add("own declaration count exact",[...text.matchAll(/^(?:private )?(?:theorem|def|abbrev|structure) /gm)].length===5);
 add("four exact axiom commands",same([...text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),["caps_phase79_partial_edge","caps_phase79_inlet","caps_next_base_head","caps_239_to_zero_partial_edge"]));
 add("no unsafe proof escape",!/\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\b|^\s*unsafe\b|run_tac|run_meta/m.test(text));
 add("exact three direct imports",same([...text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.W20ScalarT240.PrefixPhysical","P196.W20ScalarT240.PrefixTransport","P196.W20ScalarT240.HeadDomains"]));
 for(const [module,r] of Object.entries(refs)){
  const original=inventory.rows.find(x=>x.module===module);
  add("original source whole identity "+module,pinSame(H.pin(r.text),r.pin));
  add("accepted source SHA "+module,r.pin.sha256===original.record.source_sha256);
  add("accepted original qualification "+module,original.category==="FOUNDATION_ORIGINAL"&&original.record.qualification==="EXISTING_ACCEPTED191_ORIGINAL_IMPORT_ONLY");
  const imports=[...r.text.matchAll(/^import (\S+)\s*$/gm)].map(m=>m[1]);
  add("whole source import header "+module,same(imports,original.imports));
 }
 for(const r of [...api.own,...api.called]){
  const whole=r.module===api.module?source:refs[r.module];
  const start=r.span.byte_start??r.span.start_byte,end=r.span.byte_end??r.span.end_byte;
  add("API source pin "+r.qualified_name,pinSame(r.source,whole.pin));
  add("API exact full span "+r.qualified_name,bytesSame(H.utf8(whole.text).slice(start,end),H.utf8(r.full)));
  add("API exact full pin "+r.qualified_name,pinSame(H.pin(r.full),r.full_pin));
  add("API exact type pin "+r.qualified_name,pinSame(H.pin(r.type),r.type_pin));
  add("API exact body pin "+r.qualified_name,pinSame(H.pin(r.body),r.body_pin));
  add("API type/body reconstruction "+r.qualified_name,r.type+r.separator+r.body===r.full);
  add("API physical source path "+r.qualified_name,r.source_file===(r.module===api.module?"source/":"reference/")+r.module.replaceAll(".","/")+".lean.txt");
 }
 const own=n=>api.own.find(r=>r.name===n),call=n=>api.called.find(r=>r.name===n);
 add("actual edge supplier includes true modulo destination",call("capsB").full.includes("rows.getD ((t + 1) % 240) []"));
 add("accepted prefix supplier keeps actual suffix/scalar",call("edge_partial_prefix").type.includes("(norm (src.drop k).reverse (scalarCarry t)).2"));
 add("accepted prefix supplier k positive and within width",call("edge_partial_prefix").type.includes("(hk0 : 0 < k)")&&call("edge_partial_prefix").type.includes("(hkw : k ≤ width)"));
 add("accepted add80 bound",call("partialEdgeB_add80").type.includes("(ht : t < 160)"));
 add("accepted add160 bound",call("partialEdgeB_add160").type.includes("(ht : t < 80)"));
 add("port helper fixed actual Q Z c",own("phase79_checker").type.includes("partialEdgeB (b+79) Q Z c = partialEdgeB 79 Q Z c"));
 add("port helper only existing offset lemmas",own("phase79_checker").body.includes("partialEdgeB_add80 79 Q Z c")&&own("phase79_checker").body.includes("partialEdgeB_add160 79 Q Z c"));
 const edge=own("caps_phase79_partial_edge");
 for(const atom of ["(hc : capsB width rows = true)","(hb : b = 0 ∨ b = 80 ∨ b = 160)","(hk0 : 0 < k)","(hkw : k ≤ width)","((rows.getD (b+79) []).take k)","((rows.getD ((b+80)%240) []).take k)","(scalarCarry (b+79))"])
  add("exact public bridge premise/actual expression "+atom,edge.type.includes(atom));
 add("actual caps edge selected at b+79",edge.body.includes("List.all_eq_true.mp hh.2 (b+79) (List.mem_range.mpr ht)"));
 add("physical supplier used at b+79",edge.body.includes("edge_partial_prefix width (b+79) (rows.getD (b+79) [])"));
 add("cyclic index retained before rewrite",edge.body.includes("(rows.getD ((b+79+1)%240) []) k he ht hk0 hkw"));
 add("only arithmetic target rewrite",edge.body.includes("have hn : (b+79+1)%240 = (b+80)%240 := by omega"));
 add("nonmoving boundary retains k cells",edge.body.includes("have ha : advance (b+79) = 0")&&edge.body.includes("rw [hn, ha, Nat.sub_zero] at hp"));
 add("no scalar offset identity",!edge.body.includes("scalarCarry_add")&&!edge.body.includes("scalarCarry 79"));
 const inlet=own("caps_phase79_inlet");
 add("Fin2 result retains exact actual scalar carry",inlet.type.includes("∃ c : Fin 2")&&inlet.type.includes("c.val = (norm ((rows.getD (b+79) []).drop k).reverse")&&inlet.type.includes("(scalarCarry (b+79))).2"));
 add("inlet constructed from same necessary edge",inlet.body.includes("caps_phase79_partial_edge width rows hc b hb k hk0 hkw")&&inlet.body.includes("Nat.lt_succ_of_le hh.1.1.2"));
 add("no independent inlet chosen",inlet.body.includes("rfl, he")&&!/⟨[01],/.test(inlet.body));
 const head=own("caps_next_base_head");
 add("next head same actual cyclic row",head.type.includes("headDigit ((rows.getD ((b+80)%240) []).take k) = 17"));
 add("next head accepted actual domain",head.body.includes("caps_head_domain width rows hc ((b+80)%240)")&&head.body.includes("Nat.mod_lt _ (by decide)"));
 add("next head known port domain only",head.body.includes("headDomain ((b+80)%240) = [17]")&&head.body.includes("rcases hb with rfl | rfl | rfl <;> rfl"));
 add("next head positive take proof",head.type.includes("(hk0 : 0 < k)")&&head.body.includes("cases k with")&&head.body.includes("cases (rows.getD ((b+80)%240) [])"));
 const wrap=own("caps_239_to_zero_partial_edge");
 add("explicit source239/destination0",wrap.type.includes("(rows.getD 239 [])")&&wrap.type.includes("(rows.getD 0 [])")&&wrap.type.includes("(scalarCarry 239)"));
 add("explicit wrap is direct b160 specialization",wrap.body.includes("caps_phase79_partial_edge width rows hc 160")&&wrap.body.includes("(Or.inr (Or.inr rfl)) k hk0 hkw"));
 add("proof does not import pending cyclic provider",!text.includes("import P196.W20ScalarT240.CyclicPrefixPhysical"));
 add("proof does not import qualified Forward",!text.includes("import P196.W20ScalarT240.ActualPrefixForward"));
 add("existing Late module unchanged context only",api.context_only_sources[0].source.git_blob==="38c226ac2c25589206660c9cc8fd6ff851f64afc");
 const failed=checks.filter(c=>!c.pass);
 return {schema:"p196-late-prefix-boundary-author-static-comparison-v1",status:failed.length?"FAIL":"PASS_SOURCE_ONLY",source:source.pin,counts:{checks:checks.length,passed:checks.length-failed.length,failures:failed.length,own:5,called:21,old_sources:12,new_sources:1,prints:4},checks,failed,invocations:{Lean:0,physical_predicate:0,recurrence:0,original_query:0,original_payload:0}};
}