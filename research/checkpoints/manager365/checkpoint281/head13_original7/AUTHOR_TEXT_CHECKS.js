return function(input){
  const {source,audit,old,previous,core,defs,extension,two,api,inverse,H,formatPreimage,auditPreimage}=input;
  const checks=[];
  function c(name,ok,details){checks.push({name,pass:!!ok,...(details?{details}:{})});}
  const norm=s=>s.replace(/\s+/g," ").trim();
  const binder=s=>s.slice(s.indexOf("\n    (t L : Nat)"),s.indexOf(" :\n"));
  const header=(s,n)=>{const m=new RegExp("(?:(?:private )?theorem|def) "+n+"\\b").exec(s);if(!m)throw Error("Missing "+n);return s.slice(m.index,s.indexOf(":=",m.index)).trimEnd();};
  const ns="Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual";
  c("selected source identity",H.ident(source).git_blob==="a20887f978f3ade25432fabc28f771b11120712a");
  c("selected full audit identity",H.ident(audit).git_blob==="7e8c7c286e313c6d373b49f30cfd697f5e0e98c5");
  c("parent274 exact identity",H.ident(old).git_blob==="21e960aeb7fdd14d92918182fe1642541851e593");
  c("parent275 exact identity",H.ident(previous).git_blob==="99a7d8e489355be2ef5bdfe209d87ca0b0b600bc");
  c("frozen projection exact identity",H.ident(core).git_blob==="b83499cd4221e88d771d00b4d138c503064fd87a");
  c("three direct imports fixed",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify([
    "import P196.Direct196Nongrowth.TwoEntryActualPrefixResidual",
    "import P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary",
    "import P196.Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility"]));
  c("only original two local options",JSON.stringify(source.match(/^set_option .+$/gm))===JSON.stringify(["set_option autoImplicit false","set_option Elab.async false"]));
  c("audit only own module",JSON.stringify(audit.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual"]));
  c("audit parent and own namespaces explicit",audit.includes("open Direct196Nongrowth\n")&&audit.includes("open "+ns+"\n"));
  c("public inventory exactly two predicates and one theorem",(source.match(/^def /gm)||[]).length===2&&(source.match(/^theorem /gm)||[]).length===1);
  c("exactly two private glue lemmas",(source.match(/^private theorem /gm)||[]).length===2);
  c("source three exact query names",JSON.stringify(source.match(/^#print axioms .+$/gm))===JSON.stringify(defs.map(x=>"#print axioms "+x.name).concat(["#print axioms first_hit_two_source_compatibility"])));
  c("audit same three exact query names",JSON.stringify(audit.match(/^#print axioms .+$/gm))===JSON.stringify(defs.map(x=>"#print axioms "+ns+"."+x.name).concat(["#print axioms "+ns+".first_hit_two_source_compatibility"])));
  c("full audit 3 examples 13 arguments",(audit.match(/^example\b/gm)||[]).length===3&&api.public_api.reduce((a,x)=>a+x.arity,0)===13);
  for(const d of defs){
    c("exact source definition body "+d.name,source.includes("def "+d.name+" "+d.params+" : Prop :=\n  "+d.body));
    const start=audit.indexOf("example "+d.params+" :\n    "+d.name+" "+d.args+" ↔\n    (");
    const bs=start<0?-1:audit.indexOf("↔\n    (",start)+"↔\n    (".length;
    const be=bs<0?-1:audit.indexOf(") := Iff.rfl",bs);
    c("full Iff.rfl audit body "+d.name,bs>=0&&be>=bs&&norm(audit.slice(bs,be))===norm(d.body));
  }
  const oh=header(old,"first_hit_two_source_residual"),nh=header(source,"first_hit_two_source_compatibility");
  c("all original seven caller binders literal",binder(oh)===binder(nh));
  c("head13 absent from original caller binders",!binder(nh).includes("13")&&!binder(nh).includes("SourceGuard")&&!binder(nh).includes("hlater"));
  c("whole old result returned first",nh.endsWith("(IncomingEntryCases t L d ∧ RefinedEntryCases t L d) ∧\n      CompatibleEntryCases t L d"));
  c("old public theorem invoked once with same seven inputs",(source.match(/have hOld := first_hit_two_source_residual t L d ht hcan hfirst hpal/g)||[]).length===1);
  c("old overflowing disjunct unchanged",source.includes("rcases hOld.2 with hover | hnongrowth\n  · exact Or.inl hover"));
  c("new branch retains same k g W e and all old fields",source.includes("⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater, hentry, hresidual, ?_⟩"));
  c("head13 condition strictly inside k2 implication",extension.inserted===" ∧\n      (k = 2 → columnSum g W 0 = 13 →\n        HeadThirteenAncestry (t - 2) W g)");
  c("old predicate body exact parent",old.includes("def RefinedEntryCases (t L : Nat) (d : Nat → Nat) : Prop :=\n  "+extension.old_body));
  c("sole predicate insertion forward exact",extension.old_body.slice(0,extension.offset)+extension.inserted+extension.old_body.slice(extension.offset)===extension.new_body);
  c("sole predicate insertion inverse exact",extension.new_body.slice(0,extension.offset)+extension.new_body.slice(extension.offset+extension.inserted.length)===extension.old_body);
  c("two-ancestor complete original return retained",defs[0].body===two.normalized_old_return+two.appended);
  const ancestorHeader=header(previous,"actual_head_thirteen_two_ancestors");
  c("two-ancestor supplier header literal",ancestorHeader===two.old_header.trimEnd());
  const ret=ancestorHeader.slice(ancestorHeader.indexOf("∃ p P h H,")).replace(/\bt\b/g,"tau").replace(/\bL\b/g,"W").trimEnd();
  c("only two ancestor parameter-token renames",ret===two.normalized_old_return);
  c("both oldest predecessor modes retained",defs[0].body.includes("columnSum h H 0 = 3")&&defs[0].body.includes("columnSum h H 0 = 15")&&defs[0].body.includes("p 0 = 5 ∧ p (P - 1) = 1"));
  c("full SourceGuard derived from old k2 result",source.includes("(hresidual rfl).2.1 h13")&&source.includes("(hguard : Direct196History100.SourceGuard (columnSum g W) W)"));
  c("same canonical ancestors called from t-2",source.includes("TwoEntryTwoAncestorBoundary.actual_head_thirteen_two_ancestors\n      (t - 2) W g (by omega) hg h13"));
  c("oldest original clock and age exact",source.includes("have hclock : t - 2 - 2 = t - 4 := by omega")&&source.includes("have hage : 106 ≤ t - 4 := by omega"));
  c("room derived by accepted width and same canonical uniqueness",source.includes("DecimalWidthGrowth.numeric196_width_bounds (t - 4)")&&source.includes("canonical_unique hh4 ha").valueOf()&&source.includes("have hH3 : 3 ≤ H := by omega"));
  c("two computed successors retain actual clocks",source.includes("canonical_next_overflow (orbit 196 (t - 2)) g W hg hgrow")&&source.includes("(orbit 196 (t - 1)) rd (W + 1) hrCan hr0"));
  c("hlater applied to both computed canonical rows",source.includes("hlater (t - 1) (by omega) (by omega) rd (W + 1) hrCan")&&source.includes("hlater t (by omega) (Nat.le_refl t) (output r) (W + 1) hsCan"));
  c("two full incoming maps used by necessity bridge",source.includes("H W h p g hh hp hg hHP hPG hH3 hmodes\n      hpout hp6 hpback hgrow h13 hrout hsout hguard"));
  c("accepted FwdW3 bound 100 belongs to SAME oldest actual row",header(core,"actual_guard_survives").includes("(ht : 100 ≤ t) (hcan : Canonical (orbit 196 t) d H)")&&source.includes("(t - 4) H W h (columnSum p W) (columnSum g W) growing\n    (by omega) hh4 hprojection.1"));
  c("all four shared inner carry cuts retained",defs[0].body.includes("(H - 3)")&&defs[0].body.includes("(P - 3)")&&defs[0].body.includes("(W - 3)")&&defs[0].body.includes("(W - 2)"));
  c("all same ancestry witnesses returned",source.includes("⟨p, W, h, H, hp, hh, rfl, hpout, hp6, hpback, hHP, hPG,\n    hmodes, ?_, hH3, growing, hprojection, hsurvives.2⟩"));
  c("full theorem imported audit exact type and public application",audit.includes("example"+nh.slice("theorem first_hit_two_source_compatibility".length)+" :=\n  "+ns+".first_hit_two_source_compatibility t L d ht hcan hfirst hpal"));
  c("no proof escape or unproved declaration",!/\b(sorry|admit|axiom|unsafe)\b/.test(source));
  c("no new finite table or classifier or enumeration",!/\b(decide|native_decide|interval_cases|survivingRows|enumerate|FwdW3\.fset)\b/.test(source));
  c("source explicit source-only status",source.includes("SOURCE_ONLY_UNCOMPILED"));
  c("format correction exact and mathematical tokens unchanged",formatPreimage.body.replaceAll(": Prop :=  ",": Prop :=\n  ")===source&&norm(formatPreimage.body)===norm(source));
  c("audit namespace correction exact",auditPreimage.body.replace(auditPreimage.anchor,auditPreimage.anchor+auditPreimage.inserted)===audit);
  c("inverse binds selected identities",inverse.selected_source.git_blob===H.ident(source).git_blob&&inverse.selected_audit.git_blob===H.ident(audit).git_blob);
  return {schema:"p196.original-seven.author-text-checks.v1",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),execution:"JavaScript text, identity and exact-body comparisons only. No Lean/parser/kernel/native/checker or new finite enumeration."};
};