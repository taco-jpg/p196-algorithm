function reviewZeroRun(input,H){
  const checks=[];function ok(id,value,detail){checks.push({id,pass:!!value,...(detail===undefined?{}:{detail})});if(!value)throw Error(id);}
  const src=input.source,audit=input.audit,T=JSON.parse(input.types),A=JSON.parse(input.apis),P=JSON.parse(input.parentTypes);
  const R=new Function(T.reader.text+";return makeTypeReader;")()();
  const ws=s=>s.replace(/\s+/g,"");
  const defs=Object.fromEntries(Object.entries(T.definitions).map(([n,d])=>[n,{params:d.params,ast:d.ast}]));
  const norm=R.normalizer(defs);
  const nominal={FullProfiledRun:"Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun",ProfiledRun:"Direct196Nongrowth.ProfiledFrontier.ProfiledRun",NongrowthRun:"Direct196Nongrowth.GlobalFrontier.NongrowthRun",TerminalGuard:"Direct196Nongrowth.FullProfiledFrontier.TerminalGuard"};
  function zeroAlias(a){if(a[0]==="id"&&a[1]==="Decimal196Conjecture")return["app",["id","IsLychrel"],["num","196"]];return a.map(x=>Array.isArray(x)?zeroAlias(x):x);}
  function qualified(a){if(a[0]==="free")return["free",nominal[a[1]]??a[1]];return a.map(x=>Array.isArray(x)?qualified(x):x);}
  function normal(a){return qualified(norm(zeroAlias(a)));}
  function header(s,name){const clean=R.strip(s),re=new RegExp("^(?:private )?theorem "+name+"\\b","m"),m=re.exec(clean);if(!m)throw Error("API missing "+name);return clean.slice(m.index,clean.indexOf(":=",m.index)).trim();}
  ok("exact_source_pin",H.fingerprint(src).git_blob_sha1===T.source.git_blob_sha1);
  ok("exact_audit_pin",H.fingerprint(audit).git_blob_sha1===T.audit.git_blob_sha1);
  ok("reader_embedded_pin",H.fingerprint(T.reader.text).git_blob_sha1===T.reader.pin.git_blob_sha1);
  ok("renderer_embedded_pin",H.fingerprint(T.renderer.text).git_blob_sha1===T.renderer.pin.git_blob_sha1);
  ok("foundation_zero_argument_conjecture_alias",input.dependencies["8a865176625283648a8a20dd2411ed77670eb0a2"].includes("def Decimal196Conjecture : Prop := IsLychrel 196"));
  const typeRows=[];
  for(const face of T.interfaces){
    const a=R.declaration(src,face.name),b=R.declaration(audit,face.name+"_literal");
    ok("arity_"+face.name,a.groups.length===face.arity&&b.groups.length===face.arity);
    for(let i=0;i<a.groups.length;i++)ok("binder_name_"+face.name+"_"+i,a.groups[i].name===b.groups[i].name);
    const components=[...a.groups.map((g,i)=>({field:g.name,left:g.ast,right:b.groups[i].ast})),{field:"RESULT",left:a.resultAst,right:b.resultAst}];
    for(const item of components){const left=normal(item.left),right=normal(item.right),equal=JSON.stringify(left)===JSON.stringify(right);typeRows.push({interface:face.name,field:item.field,equal,normalized_bytes:JSON.stringify(left).length});ok("full_type_"+face.name+"_"+item.field,equal);}
    const expected="by exact P196.Research.OneEightLow111FirstHitHeadElevenZeroRunAncestry."+face.name+" "+a.groups.map(g=>g.name).join(" ");
    ok("literal_exact_application_"+face.name,ws(b.body)===ws(expected));
  }
  for(const name of T.new_definition_names){const actual=R.defFrom(src,name),expected=T.definitions[name];ok("current_definition_"+name,JSON.stringify(actual.params)===JSON.stringify(expected.params)&&JSON.stringify(actual.ast)===JSON.stringify(expected.ast));}
  for(const [name,parent]of Object.entries(P.definitions)){const current=T.definitions[name];ok("whole_parent_template_"+name,current&&JSON.stringify(current.params)===JSON.stringify(parent.params)&&JSON.stringify(current.ast)===JSON.stringify(parent.ast)&&current.raw_definition===parent.raw_definition);}
  for(const row of A.public_apis){ok("public_api_"+row.key+"_"+row.name,ws(header(input.dependencies[row.source.git_blob_sha1],row.name))===ws(row.header));}
  for(const row of A.retained_private_constants){
    ok("private_api_"+row.macro,ws(header(input.dependencies[row.source.git_blob_sha1],row.qualified.split(".").at(-1)))===ws(row.header));
    const exact='local macro "'+row.macro+'" : term =>\n  pure (Lean.mkIdent (Lean.mkPrivateNameCore\n    '+String.fromCharCode(96)+row.module+'\n    '+String.fromCharCode(96)+row.qualified+'))';
    ok("private_name_binding_"+row.macro,src.includes(exact));
  }
  ok("exact_private_name_core",input.privateName.includes("Name.mkNum (privateHeader ++ mainModule) 0 ++ n"));
  ok("exact_private_name_source_pin",H.fingerprint(input.privateName).git_blob_sha1===A.standard_private_name.pin.git_blob_sha1);
  ok("nine_explicit_private_references",(src.match(/^local macro /gm)||[]).length===9);
  ok("imports_exact",JSON.stringify(src.match(/^import .*$/gm))===JSON.stringify(["import OneEightLow111FirstHitHeadElevenZeroSecondBoundaryCore","import Lean.PrivateName"]));
  ok("audit_import_exact",audit.startsWith("import OneEightLow111FirstHitHeadElevenZeroRunAncestryCore\n"));
  ok("source_and_audit_eight_outputs",(src.match(/^#(?:check|print axioms) /gm)||[]).length===8&&(audit.match(/^#(?:check|print axioms) /gm)||[]).length===8);
  ok("four_public_four_literal",(src.match(/^theorem /gm)||[]).length===4&&(audit.match(/^theorem /gm)||[]).length===4);
  ok("nominal_fullprofile_retained",audit.includes("Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun"));
  ok("no_unproved_or_native_tactics",!/^\s*(?:axiom|opaque|sorry|admit|native_decide)\b/m.test(R.strip(src)));
  const ordered=[
    "have margin := zero_run_room","obtain ⟨time,widthFive⟩",
    "Direct196Overflow.ZeroGapASecondActual.previous_columns t W d",
    "have firstActual := actual_longCompatible","rw [first_prefix_rows m] at firstMember",
    "Direct196Overflow.ZeroGapASecondActual.previous_columns (t-1) W e",
    "have earlierFit : m+3≤J","have secondActual := actual_longCompatible",
    "rw [second_prefix_rows m] at secondMember","have surviving :",
    "retainedDeadPrefix (t-2) J f","have qGrow := retainedFourteenCarry",
    "have earlierSize : J=W-1","exact ⟨time,margin,e,f"
  ];let previous=-1;for(let i=0;i<ordered.length;i++){const at=src.indexOf(ordered[i]);ok("actual_extraction_order_"+i,at>previous&&at>=0,ordered[i]);previous=at;}
  ok("full_both_successor_maps",src.includes("nextColumns (columnSum f (W-1)) (W-1) i=columnSum e W i")&&src.includes("nextColumns (columnSum e W) W i=columnSum d W i"));
  ok("no_follower_in_original_eight",T.interfaces[0].arity===8&&!/follower|tail|m\+5/.test(T.interfaces[0].header));
  ok("global_parent_first_conjunct",src.includes("FullHeadElevenZeroSecondCases t L d ∧"));
  ok("selected_parent_first_conjunct",src.includes("HeadElevenZeroSecondProfiled t L W d e g ∧"));
  ok("new_two_predecessor_times_widths",src.includes("Canonical (orbit 196 (t-1)) e W ∧")&&src.includes("Canonical (orbit 196 (t-2)) f (W-1) ∧"));
  ok("old_dead_prefix_not_reproved",src.includes("retainedDeadPrefix (t-2) J f")&&!src.includes("dead_checked"));
  return {comparisons:checks,passed:checks.length,type_rows:typeRows,current_source_changes:0,scalar_or_inverse_or_orbit_runs:0,author_suite_runs:0};
}
