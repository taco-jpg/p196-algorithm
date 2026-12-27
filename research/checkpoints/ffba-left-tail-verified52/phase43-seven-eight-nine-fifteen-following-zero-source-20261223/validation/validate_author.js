function validateFollowingZero(input,H,decl){
 const rows=[]; const ok=(name,test,detail)=>rows.push({name,pass:!!test,...(detail===undefined?{}:{detail})});
 const {source,source_pin,declarations,contracts,bank,suppliers,macros,std,std_sources,constructors,parents,core,findings}=input;
 const id=H.id(source); for(const k of ["bytes","sha256","git_blob"])ok("source."+k,id[k]===source_pin[k]);
 const bodyDecls=declarations.filter(x=>x.kind==="theorem");
 ok("declaration.theorems10",bodyDecls.length===10);
 ok("declaration.abbrev1",declarations.filter(x=>x.kind==="abbrev").length===1);
 ok("audit.count9",(source.match(/^#print axioms /gm)||[]).length===9);
 ok("macro.new3",(source.match(/^macro "/gm)||[]).length===3);
 ok("source.import",source.split("\n")[0]==="import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenLateZero");
 ok("source.maxHeartbeats",source.includes("set_option maxHeartbeats 4000000"));
 ok("source.no_holes_or_native",!/\b(sorry|admit|native_decide|by_contra)\b|^axiom\s/m.test(source));
 ok("source.isolated_omega",(source.match(/\bomega\b/g)||[]).length===1);
 for(const d of declarations){
  const fresh=decl(source,d.name);ok("own.full."+d.name,fresh.full===d.full);ok("own.header."+d.name,fresh.header===d.header);
  ok("own.hash."+d.name,H.id(d.full).sha256===d.identity.sha256);
  if(d.kind==="theorem")ok("body.finding."+d.name,findings.some(x=>x.name===d.name&&x.complete_body_read));
 }
 ok("project.count50",contracts.length===50);ok("bank.count38",Object.keys(bank).length===38);
 for(const c of contracts){
  const s=bank[c.module];ok("api.supplier."+c.name,!!s);
  const d=decl(s.text,c.name),expected=["theorem","lemma"].includes(d.kind)?d.header:d.full;
  ok("api.complete."+c.name,c.contract===expected);
  for(const k of ["bytes","sha256"])ok("api."+k+"."+c.name,H.id(c.contract)[k]===c[k]);
  ok("api.full_source."+c.name,H.id(s.text).sha256===c.full_source_identity.sha256);
 }
 for(const s of suppliers){
  const t=bank[s.module].text,p=H.id(t);for(const k of ["bytes","sha256","git_blob"])ok("supplier."+k+"."+s.module,p[k]===s[k]);
  const tuple=core.pairs.find(x=>x.module===s.module&&x.source_sha256===s.sha256);
  ok("supplier.status."+s.module,(s.status==="ACCEPTED655_EXACT_SOURCE")===!!tuple);
  if(tuple)ok("supplier.tuple."+s.module,JSON.stringify(tuple)===JSON.stringify(s.accepted_tuple));
 }
 ok("supplier.accepted13",suppliers.filter(x=>x.status==="ACCEPTED655_EXACT_SOURCE").length===13);
 for(const m of macros){
  const d=m.new_alias?source:bank[m.defining_module].text,t=bank[m.target_module].text;
  ok("alias.definition."+m.name,d.includes(m.complete_macro));
  ok("alias.private_body."+m.name,decl(t,m.target_name).full===m.complete_target_body);
  ok("alias.private_header."+m.name,decl(t,m.target_name).header===m.complete_target_header);
  ok("alias.pure."+m.name,m.pure_identifier_alias&&m.complete_macro.includes("pure (Lean.mkIdent (Lean.mkPrivateNameCore"));
  ok("alias.module."+m.name,m.complete_macro.includes("`"+m.target_module));
  ok("alias.name."+m.name,m.complete_macro.includes("`"+m.qualified_target));
  ok("alias.actual_use."+m.name,new RegExp("\\b"+m.name+"\\b").test(source));
 }
 ok("standard.count42",std.length===42);ok("standard.full8",Object.keys(std_sources).length===8);
 for(const s of std){
  const t=std_sources[s.full_source_path];ok("standard.full_text."+s.name,typeof t==="string"&&t.includes(s.complete_declaration));
  for(const k of ["bytes","sha256","git_blob"])ok("standard.contract."+k+"."+s.name,H.id(s.complete_declaration)[k]===s.identity[k]);
  ok("standard.source_hash."+s.name,H.id(t).sha256===s.full_source_identity.sha256);
 }
 for(const c of constructors){
  const t=std_sources[c.exact_packet_source_path];ok("constructor.text."+c.name,t.includes(c.complete_definition));
  ok("constructor.hash."+c.name,H.id(c.complete_definition).sha256===c.sha256);
  ok("constructor.source."+c.name,H.id(t).sha256===(c.source_sha256||c.source_identity.sha256));
 }
 for(const p of parents){
  const old=contracts.find(x=>x.name===p.parent).contract,now=declarations.find(x=>x.name===p.current);
  ok("parent.return.literal."+p.current,now.header.includes(p.parent_return));
  ok("parent.return.once."+p.current,now.header.split(p.parent_return).length===2);
  ok("parent.return.hash."+p.current,H.id(p.parent_return).sha256===p.parent_return_identity.sha256);
  const args=(header,name)=>{let s=header.slice(header.indexOf(name)+name.length);const z=/\)\s*:\s*\n/.exec(s);return s.slice(0,z.index+1);};
  ok("parent.args."+p.current,args(old,p.parent)===args(now.header,p.current));
  ok("parent.call."+p.current,now.full.includes(p.old_call));
  ok("parent.kept."+p.current,now.full.includes("refine ⟨hKeep,?_⟩"));
  ok("parent.guards."+p.current,now.full.includes("intro h11 hone ht9 h15\n  exact nine_fifteen_following_zero Q (hKeep.2 h11 hone ht9 h15)"));
 }
 const markers=[
 "have hRsame : R48=E",
 "have hZeroH : TenLateZeroSources H V B (Q 57)",
 "hDdef : D=aligned E 1 0",
 "hFdef : F=aligned C 0 1",
 "(hCD : C.length=D.length) (hHF : H.length=F.length)",
 "(h50 : ninePhase50Tail D=C++[16]) (h52 : ninePhase52Tail F=H++[10])",
 "(h48 : onePhase48Tail (9::X)=E++[4])",
 "have hC0ne : C0≠[]",
 "have hH0ne : H0≠[]",
 "have hXne : X≠[]",
 "(Nat.add_assoc 4 4 (exitCarry C1.reverse 1)).symm",
 "8+exitCarry D 0","2+exitCarry X 0",
 "nine_fifteen_fifth_eleven_reverse_zero Q hKeep hEleven",
 "(eleven_one_nine_fifth_ten_reverse_zero Q hJoin hTen).2",
 "open PhaseFortyThreeSevenEightElevenOneNineFifteenFollowing"
 ];
 for(const m of markers)ok("actual_word_marker."+m,source.includes(m));
 const names=bodyDecls.filter(d=>d.public).map(x=>x.name);
 for(const name of names)ok("audit.public."+name,source.includes("#print axioms "+name+"\n"));
 return {schema:"p196-followingzero-author-static-validation/v1",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,execution:{compiler:0,checker:0,native:0,provider:0,original_endpoint:0,executor:0},scope:"Only text, exact interface, data and preservation checks. No Lean elaboration or proof execution."};
}
