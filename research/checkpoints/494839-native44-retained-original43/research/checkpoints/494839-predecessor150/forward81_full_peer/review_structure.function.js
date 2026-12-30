function reviewForward81Structure(input,H,decls) {
  const checks=[],records=[],partitions=[],treeRecords=[];
  const check=(name,ok,details=null)=>{checks.push({name,pass:!!ok,details});if(!ok)throw Error(name);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ns="W20ScalarT240.Terminal22FiveRowJointCut",base="P196.W20ScalarT240.Terminal22FiveRowJointCut";
  const files=new Map(input.files.map(f=>[f.module,f]));
  const actualNames=new Set(),modulesChecked=new Set();
  const row=q=>"["+q.join(",")+"]";
  const matrix=qs=>"["+qs.map(row).join(", ")+"]";
  const balanced=qs=>{if(qs.length===0)return ".empty";const pivot=qs.length>>1;return "(.node "+balanced(qs.slice(0,pivot))+" "+row(qs[pivot])+" "+balanced(qs.slice(pivot+1))+")";};
  const appendRight=xs=>{let out=xs.at(-1);for(let i=xs.length-2;i>=0;i--)out=xs[i]+" ++ ("+out+")";return out;};
  const andRight=xs=>{let out=xs.at(-1);for(let i=xs.length-2;i>=0;i--)out="And.intro ("+xs[i]+") ("+out+")";return out;};
  const decl=(name,full)=>({name,full});
  function inspect(module,imports,expected,prints) {
    const f=files.get(module);check("module_exists:"+module,!!f);
    const pin=H.pin(f.text);check("whole_identity:"+module,pin.git_blob===f.git_blob&&pin.bytes===f.bytes&&pin.sha256===f.sha256,pin);
    const got=decls(f.text);
    check("declaration_count:"+module,got.length===expected.length,{expected:expected.length,actual:got.length});
    for(let i=0;i<expected.length;i++){const d=got[i],e=expected[i];check("complete_declaration:"+module+":"+e.name,d.name===e.name&&d.full===e.full,{type:d.type_pin,body:d.body_pin,full:d.full_pin});check("unique_declaration:"+e.name,!actualNames.has(e.name));actualNames.add(e.name);records.push({module,source:pin,...d});}
    const actualImports=[...f.text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
    const actualPrints=[...f.text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
    check("exact_imports:"+module,eq(actualImports,imports),actualImports);
    check("exact_axiom_commands:"+module,eq(actualPrints,prints),actualPrints);
    let rest=f.text;
    for(const d of got)rest=rest.replace(d.full,"");
    const fixed=[
      ...imports.map(x=>"import "+x),
      "namespace "+ns,
      "open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership",
      "open FiveRowCarryTaggedPrefixTransport ClockZeroFiveRowCellFinite",
      "set_option autoImplicit false","set_option Elab.async false",
      "set_option maxHeartbeats 12000000","set_option maxRecDepth 100000",
      ...prints.map(x=>"#print axioms "+x),"end "+ns
    ];
    for(const s of fixed){check("one_top_level:"+module+":"+s,rest.split(s).length===2);rest=rest.replace(s,"");}
    check("complete_residual_source:"+module,rest.trim()==="");
    check("no_proof_shortcut:"+module,!/\b(sorry|admit|native_decide|unsafe|by_contra)\b/.test(f.text));
    modulesChecked.add(module);
  }
  check("source_index_scope",input.index.status==="SOURCE_ONLY_NOT_INVOKED"&&input.index.files.length===81);
  check("union_pin",eq(input.index.union,H.pin(input.unionText)));
  check("generator_pin",eq(input.index.generator,H.pin(input.generatorText)));
  check("external_generic_pin",eq(input.index.generic_transport,H.pin(input.genericText)));
  check("external_extra_pin",eq(input.index.extra_cells,H.pin(input.extraText)));
  inspect(base+"Guards",["P196.W20ScalarT240.FiveRowCarryTaggedPrefixTransport","P196.W20ScalarT240.ClockZeroFiveRowDeltaCellFinite","P196.W20ScalarT240.Terminal22TenOneTwoSevenCutGuards"],[
    decl("targetGuard","def targetGuard (s : Nat) (q : List Nat) : Bool :=\n  Terminal22TenOneTwoSevenCut.targetGuard s q"),
    decl("members_selectTrees","theorem members_selectTrees (a b c : Nat) (trees : List PrefixTree) :\n    members (selectTree a b c trees)=selectRows a b c (trees.map members) := by\n  unfold selectTree selectRows\n  generalize tagIndex a b c = n\n  induction trees generalizing n with\n  | nil => simp [List.getD, members]\n  | cons t ts ih =>\n      cases n with\n      | zero => rfl\n      | succ n => exact ih n")
  ],["members_selectTrees"]);
  check("exact_phases",eq(input.union.levels.map(l=>l.phase),Array.from({length:15},(_,i)=>23+2*i)));
  for(const l of input.union.levels) {
    const s=l.phase;
    check("eight_families:"+s,l.families.length===8);
    check("family_counts:"+s,eq(l.counts,l.families.map(x=>x.length)));
    for(let tag=0;tag<8;tag++){const qs=l.families[tag];check("retained_finite_rows:"+s+":"+tag,qs.every(q=>Array.isArray(q)&&q.length>0&&q.every(v=>Number.isInteger(v)&&v>=0&&v<=18)));check("distinct_rows:"+s+":"+tag,new Set(qs.map(JSON.stringify)).size===qs.length);treeRecords.push({phase:s,tag,rows:qs,tree_text:balanced(qs),source:files.get(base+"Tree"+s).git_blob});}
    inspect(base+"Tree"+s,[base+"Guards"],[
      decl("pTrees"+s,"def pTrees"+s+" : List PrefixTree :=\n  ["+l.families.map(balanced).join(",\n   ")+"]"),
      decl("pAt"+s,"def pAt"+s+" : List (List (List Nat)) := pTrees"+s+".map members"),
      decl("members_select"+s,"theorem members_select"+s+" (a b c : Nat) :\n    members (selectTree a b c pTrees"+s+")=selectRows a b c pAt"+s+" :=\n  members_selectTrees a b c pTrees"+s)
    ],["members_select"+s]);
    if(s===51)continue;
    const parts=[];
    const g=[1,2,3,4].map(i=>"(targetGuard "+(s+i)+")").join(" ");
    const statement=name=>"fiveRowStepClaim "+s+" "+name+" pTrees"+(s+2)+" extendedCellB "+g;
    for(let tag=0;tag<8;tag++)for(let offset=0;offset<l.families[tag].length;offset+=16) {
      const name="part"+s+"_"+tag+"_"+String(offset/16).padStart(3,"0");
      const rows=l.families[tag].slice(offset,offset+16);
      const slots=Array.from({length:8},(_,i)=>i===tag?matrix(rows):"[]");
      parts.push({name,tag,offset,rows,definition:"def "+name+" : List (List (List Nat)) :=\n  ["+slots.join(",\n   ")+"]",proof:"theorem "+name+"_step :\n    "+statement(name)+" := by\n  unfold fiveRowStepClaim\n  decide +kernel"});
    }
    const groups=[];
    for(let first=0;first<parts.length;first+=8){const module=base+"Parts"+s+"_"+String(first/8).padStart(2,"0");groups.push(module);const group=parts.slice(first,first+8);inspect(module,[base+"Tree"+(s+2)],group.flatMap(p=>[decl(p.name,p.definition),decl(p.name+"_step",p.proof)]),group.map(p=>p.name+"_step"));}
    for(let tag=0;tag<8;tag++)check("full_partition_union:"+s+":"+tag,eq(parts.filter(p=>p.tag===tag).flatMap(p=>p.rows),l.families[tag]));
    check("bounded_partition_sizes:"+s,parts.every(p=>p.rows.length>=1&&p.rows.length<=16));
    const expressions=parts.map(p=>"selectRows c.val d.val e.val "+p.name);
    inspect(base+"Step"+s,[base+"Tree"+s,base+"Tree"+(s+2),...groups],[
      decl("partition"+s,"theorem partition"+s+" :\n  ∀ c d e : Fin 2,\n    selectRows c.val d.val e.val pAt"+s+"=\n      "+appendRight(expressions)+" := by\n  decide +kernel"),
      decl("step"+s,"theorem step"+s+" :\n    "+statement("pAt"+s)+" := by\n  intro c d e f g\n  rw [partition"+s+" c d e]\n  simp only [List.all_append, Bool.and_eq_true]\n  exact "+andRight(parts.map(p=>p.name+"_step c d e f g")))
    ],["partition"+s,"step"+s]);
    partitions.push({phase:s,source_rows:l.counts,parts:parts.map(({name,tag,offset,rows})=>({name,tag,offset,rows})),part_modules:groups});
  }
  const expectedRoots=[
    [5,1,8,10,[18,11,6,13,16,15,9,7,5,12,8,10],false],
    [5,1,17,1,[18,11,6,13,16,15,9,7,5,12,17,1],false],
    [5,1,17,10,[18,11,6,13,16,15,9,7,5,12,17,10],false],
    [6,0,9,3,[18,11,6,13,16,15,9,7,5,13,9,3],false],
    [10,1,3,15,[18,11,6,13,16,15,9,7,6,2,3,15],true]
  ];
  check("all_five_seed_scopes",eq(input.union.roots.map(r=>[r.V,r.K,r.x,r.y,r.row22,r.carry23_or24_required]),expectedRoots));
  const seedDecls=[],seedPrints=[];
  expectedRoots.forEach((r,i)=>{const name="seed"+i;seedDecls.push(decl(name,"def "+name+" : List Nat := "+row(r[4])));seedDecls.push(decl(name+"_step","theorem "+name+"_step :\n  ∀ cQ cR cS cT : Fin 2,\n    let r := (partialRaw 22 "+name+" cQ.val).drop (advance 22)\n    partialEdgeB 22 "+name+" r cQ.val=true →\n"+(r[5]?"    (cR.val=1 ∨ cS.val=1) →\n":"")+"    PrefixTreeMembership.contains r (selectTree cR.val cS.val cT.val pTrees23)=true := by\n  decide +kernel"));seedPrints.push(name+"_step");});
  inspect(base+"Seeds",[base+"Tree23"],seedDecls,seedPrints);
  inspect(base+"Finite",[...input.union.levels.filter(x=>x.phase<51).map(x=>base+"Step"+x.phase),base+"Seeds"],[decl("empty51","theorem empty51 : ∀ c d e : Fin 2,\n    selectRows c.val d.val e.val pAt51=[] := by\n  decide +kernel")],["empty51"]);
  const publicNames=new Set(files.keys()),external=new Set();
  for(const f of input.files)for(const m of [...f.text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]))if(!publicNames.has(m))external.add(m);
  check("exact_external_imports",eq([...external].sort(),["P196.W20ScalarT240.FiveRowCarryTaggedPrefixTransport","P196.W20ScalarT240.ClockZeroFiveRowDeltaCellFinite","P196.W20ScalarT240.Terminal22TenOneTwoSevenCutGuards"].sort()));
  check("all81_complete_sources",modulesChecked.size===81&&files.size===81);
  check("all794_complete_declarations",records.length===794);
  check("all354_parts",partitions.reduce((n,p)=>n+p.parts.length,0)===354);
  check("all4751_carry_rows",treeRecords.reduce((n,p)=>n+p.rows.length,0)===4751);
  check("all404_prints",input.files.reduce((n,f)=>n+[...f.text.matchAll(/^#print axioms /gm)].length,0)===404);
  check("all8_final_trees_empty",input.union.levels.at(-1).families.every(a=>a.length===0));
  return {schema:"P196.five-row-forward81-independent-structure-review.v1",status:"STATIC_FULL_SOURCE_AND_SAVED_LIST_COMPARISON_PASS_NOT_NATIVE_VERIFIED",checks,counts:{checks:checks.length,sources:81,declarations:records.length,trees:treeRecords.length,parts:354,carry_rows:4751,axiom_commands:404},source_index:H.pin(input.indexText),union:H.pin(input.unionText),declarations:records,trees:treeRecords,partitions,external_imports:[...external],generator_invoked:false,model_invoked:false,Lean_invoked:false};
}