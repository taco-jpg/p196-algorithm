(function inspect(I,receipt,helperReuse,H,helpers){
const u=eval(helpers)(I),checks=[];
const ck=(name,pass,details)=>checks.push({name,pass:!!pass,details});
const norm=u.norm,strip=u.strip;
for(const[k,b]of Object.entries(I.bodies)){const id=H.identity(b),p=I.pins[k];ck("exact_body_"+k,id.computed_git_blob===p.git_blob&&id.bytes===p.bytes&&id.sha256===p.sha256,{expected:p,observed:id});}
const raw=u.decl(I.bodies.Raw,"physical_repeated_eleven_older_ports");
const actual=u.decl(I.bodies.Actual,"actual196000_terminal100_nine_thirteen_four_older_seventh");
const parent=u.decl(I.bodies.ParentActual,"actual196000_terminal100_nine_thirteen_four_seventh_ancestors");
const re=u.examples(I.bodies.RawAudit),ae=u.examples(I.bodies.ActualAudit),pe=u.examples(I.bodies.ParentAudit);
const rw=u.witness(u.conj(actual.result)[1]),pw=u.witness(u.conj(parent.result)[1]);
const ew=u.witness(u.conj(ae[1].result)[1]),epw=u.witness(u.conj(pe[1].result)[1]);
const defStart=I.bodies.Raw.indexOf("def NineThirteenFourOlderSeventhPorts"),defEnd=I.bodies.Raw.indexOf("\nprivate theorem",defStart);
const def=I.bodies.Raw.slice(defStart,defEnd),db=def.slice(def.indexOf(": Prop :=")+9).trim();
const lambda="((fun (b s : Nat → Nat) (H : Nat) =>\n"+db+") b s H)";
const suffix=u.conj(rw.body)[1].replace("NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H","((fun (b s : Nat → Nat) (H : Nat) =>\n"+db+") (columnSum b H) (columnSum e J) H)");
ck("raw_named_full_type",norm(raw.type)===norm(re[0].type));
ck("actual_named_full_type",norm(actual.type)===norm(ae[0].type));
ck("raw_expanded_full_header",raw.header===re[1].header);
ck("actual_expanded_full_header",actual.header===ae[1].header);
ck("raw_entire_definition_expansion",norm(re[1].result)===norm(lambda));
ck("actual_new_entire_definition_expansion",norm(u.conj(ew.body)[1])===norm(suffix));
ck("original21_exact_header",actual.header===parent.header);
ck("entire_named_parent",strip(u.conj(actual.result)[0])===strip(parent.result),{characters:strip(parent.result).length});
ck("entire_expanded_parent",strip(u.conj(ae[1].result)[0])===strip(pe[1].result),{characters:strip(pe[1].result).length});
ck("same_named_witness_entire_body",strip(u.conj(rw.body)[0])===strip(pw.body),{characters:strip(pw.body).length});
ck("same_expanded_witness_entire_body",strip(u.conj(ew.body)[0])===strip(epw.body),{characters:strip(epw.body).length});
ck("same_existential_binders",rw.binders===pw.binders&&ew.binders===epw.binders);
const paths={fixed:[1,2],growing:[1,1,1,1,2],matched:[1,1,1,1,1,2],base:[1,1,1,1,1,1,1],qs:[2]};
for(const[k,p]of Object.entries(paths))ck("same_projection_"+k,norm(strip(u.proj(pw.body,p)))===norm(strip(I.same_witness_projections[k])),{path:p,projected:u.proj(pw.body,p)});
const count=h=>{let i=0,n=0;while(i<h.length){if(h[i]!=="("){i++;continue;}let d=1,j=i+1;for(;j<h.length&&d;j++){if(h[j]==="(")d++;if(h[j]===")")d--;}const b=h.slice(i+1,j-1),c=u.firstAt(b,":");if(c<0)throw Error("binder");n+=b.slice(0,c).trim().split(/\s+/).length;i=j;}return n;};
ck("complete_input_counts",count(raw.header)===12&&count(actual.header)===21,{raw:count(raw.header),actual:count(actual.header)});
ck("four_complete_examples",re.length===2&&ae.length===2);
const names=[["Raw","physical_repeated_eleven_older_ports"],["Actual","actual196000_terminal100_nine_thirteen_four_older_seventh"]];
for(const[k,n]of names){const pubs=[...I.bodies[k].matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);ck("one_public_endpoint_"+k,pubs.length===1&&pubs[0]===n&&I.bodies[k].includes("#print axioms "+n)&&I.bodies[k+"Audit"].includes("."+n));}
const physHeader="(q : Nat → Nat) (K i A p : Nat)\n    (ha : Admissible K q) (hi : 0 < i) (hKi : i < K)\n    (ho : DecimalDigits.carry q K = 1) (hp : p < 2)\n    (hprev : q (i-1) = A+9*p)\n    (hlow : DecimalDigits.carry q i = p)\n    (hupper : DecimalDigits.carry q (K-i+1) = p)\n    (hout : nextColumns q K i = A+9)";
const phys=u.decl(I.bodies.AcceptedPlusNineProvider,"growing_actual_plus_nine_balance");
ck("accepted_private_helper_complete_header",phys.header===physHeader);
ck("exact_module_private_name",I.bodies.Raw.includes("`P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext")&&I.bodies.Raw.includes("`Actual196TwoFourteenOuterOneZero.growing_actual_plus_nine_balance")&&I.bodies.AcceptedPlusNineProvider.includes("private theorem growing_actual_plus_nine_balance"));
ck("accepted_helper_original_receipt",receipt.status==="PASSED"&&receipt.source.blob===I.pins.AcceptedPlusNineProvider.git_blob&&receipt.source.sha256===I.pins.AcceptedPlusNineProvider.sha256&&receipt.object.blob==="6f75fc536a14548774ca783e09d7f271a51b96a6"&&receipt.same_object_unchanged===true&&receipt.stages.length===3&&receipt.stages.every(s=>s.status==="passed"&&s.exit_code===0&&!s.wall_timeout));
ck("reuse_record_original_receipt_equality",JSON.stringify(receipt)===JSON.stringify(helperReuse.selected_existing_provider.receipt_body));
const growing=u.decl(I.bodies.AcceptedInteriorBalance,"growing_source_balance");
ck("interior_balance_complete_bounds",growing.header.includes("(hB : 1 ≤ B) (hB8 : B ≤ 8)")&&growing.header.includes("(hp : p < 2) (ha : a < 19) (hz : z < 2) (hr : r < 2)")&&norm(growing.result)==="a = B+9*z ∧ carry a p = z");
ck("source_only_and_no_admissions",["Raw","Actual","RawAudit","ActualAudit"].every(k=>!/(^|\n)\s*(axiom|opaque)\b|\bsorry\b|\badmit\b|native_decide/.test(I.bodies[k]))&&I.bodies.Actual.includes("SOURCE_ONLY_UNCOMPILED"));
return{schema:"P196_G9_REPEATED11_INDEPENDENT_COMPARISON_V1",passed:checks.filter(x=>x.pass).length,total:checks.length,checks,full_contracts:{raw:raw.type,actual_header:actual.header},native_calls:0,lean_parser_calls:0,provider_replays:0,enumeration:0};
})
