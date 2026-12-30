function checkLowHighSmallPrefix(input,makeTypeReader,H) {
  const R=makeTypeReader(),s=input.source.raw,a=input.audit.raw,p=input.parent_source.raw;
  const types=input.types,base=input.parent_types,checks=[];
  const ck=(name,pass)=>checks.push({name,pass:!!pass});
  const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
  const names=["same_low_high_small_prefix","original_first_hit_complete31_low_high_small_prefix_join"];
  const parentNames=["same_low_before_high_switch","original_first_hit_complete31_low_before_high_switch_join"];
  ck("Exact whole current source",same(H.fingerprint(s),input.source.pin));
  ck("Exact whole current full literal",same(H.fingerprint(a),input.audit.pin));
  ck("Recovered source matches pre-reset full pin",input.source.pin.git_blob_sha1==="3377ede49d21710d40139f0c4bd1d65dade30b7e");
  ck("Recovered full audit matches pre-reset full pin",input.audit.pin.git_blob_sha1==="a8f729938532d8c2dd4ea4d3151a59665998db03");
  ck("Sole direct parent import",same(s.split("\n").filter(x=>x.startsWith("import ")),["import OneEightLow111FirstHitLowBeforeHighSwitchCore"]));
  ck("Audit imports current target only",same(a.split("\n").filter(x=>x.startsWith("import ")),["import OneEightLow111FirstHitLowHighSmallPrefixCore"]));
  ck("Exact public declaration inventory",same([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names));
  ck("Exact two literal declarations",same([...a.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names.map(n=>n+"_literal")));
  ck("Source has four exact ordered query outputs",same(s.split("\n").filter(x=>/^#(check|print axioms) /.test(x)),names.flatMap(n=>["#check "+n,"#print axioms "+n])));
  ck("Full audit has four exact ordered query outputs",same(a.split("\n").filter(x=>/^#(check|print axioms) /.test(x)),names.flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"])));
  ck("No extra evaluation commands",s.split("\n").filter(x=>x.startsWith("#")).length===4&&a.split("\n").filter(x=>x.startsWith("#")).length===4);
  ck("No proof holes or custom/native axioms",!/\b(sorry|admit|native_decide)\b|^\s*(axiom|opaque)\b/m.test(s+a));
  ck("Inherited source options exact",same(s.split("\n").filter(x=>x.startsWith("set_option ")),p.split("\n").filter(x=>x.startsWith("set_option "))));
  ck("No reserved prefix or match local binder",!/\b(have|let|intro) (prefix|match)\b/.test(R.strip(s)));
  for(let k=0;k<names.length;k++) {
    const d=R.declaration(s,names[k]),old=R.declaration(p,parentNames[k]),lit=R.declaration(a,names[k]+"_literal");
    ck(names[k]+": original public arity",d.groups.length===[10,1][k]&&d.groups.length===old.groups.length);
    ck(names[k]+": full literal arity",lit.groups.length===d.groups.length);
    for(let j=0;j<d.groups.length;j++)ck(names[k]+": exact original binder "+(j+1),same(d.groups[j],old.groups[j]));
    ck(names[k]+": retained complete normalized binder comparison",input.literal_observations[k].binders===true);
    ck(names[k]+": retained complete normalized result comparison",input.literal_observations[k].result===true);
    ck(names[k]+": no public omega",!/\bomega\b/.test(d.body));
    ck(names[k]+": literal consumes exact current theorem",lit.body.includes("P196.Research.OneEightLow111FirstHitLowHighSmallPrefix."+names[k]));
  }
  ck("Twenty-eight complete reached templates",Object.keys(types.definitions).length===28&&types.reached.length===28&&new Set(types.reached).size===28);
  for(const[name,d]of Object.entries(types.definitions)){
    ck("Complete typed template "+name,Array.isArray(d.params)&&Array.isArray(d.ast)&&(typeof d.raw_definition==="string"||name==="Matched"||name==="NineBoundary"));
    if(base.definitions[name])ck("Exact inherited definition "+name,same(d,base.definitions[name]));
    else{
      const actual=R.defFrom(s,name);
      ck("Current source definition "+name,same(actual.params,d.params)&&same(actual.ast,d.ast)&&d.raw_definition===actual.raw.header+":= "+actual.raw.body);
    }
  }
  ck("Exact reused type reader",same(types.reader,base.reader));
  ck("Exact reused alpha-safe renderer",same(types.renderer,base.renderer));
  ck("Exact accepted literal-template provenance retained",same(types.accepted_literal_template_authority,base.accepted_literal_template_authority));
  ck("Current parent genuine peer binds exact source",same(input.parent_peer.candidate,input.parent_source.pin));
  ck("Current parent genuine peer binds complete audit",same(input.parent_peer.full_audit,input.parent_audit.pin));
  ck("Parent172-comparison authority retained without execution",input.parent_peer.current_comparisons===172);
  for(const name of ["carry_zero_of_low_prefix","flat_row","reflected_row","admissible_flat_next"]){
    const d=R.declaration(s,name),old=R.declaration(p,name);
    ck("Zero-credit helper header "+name,d.header===old.header);
    ck("Zero-credit helper body "+name,d.body===old.body);
  }
  const local=R.declaration(s,"LowHighSmallPrefix").body;
  const global=R.declaration(s,"FullLowHighSmallPrefixJoin").body;
  const proof=R.declaration(s,"physical_low_high_small_prefix").body;
  const attached=R.declaration(s,names[1]).body;
  ck("Whole local LowBeforeHighSwitch parent retained",local.includes("LowBeforeHighSwitch B N b c ∧"));
  ck("Whole global FullLowBeforeHighJoin parent retained",global.includes("FullLowBeforeHighJoin N d U L ∧"));
  ck("Exact b<c and10/11/12 guard remains in output",local.includes("b<c → (B b=10 ∨ B b=11 ∨ B b=12) →"));
  ck("Every earlier same-index B is at most2",local.includes("∀ k,k<b →\n      B k≤2 ∧ C k≤4"));
  ck("Complete earlier carry rows retained",local.includes("carry B k=0 ∧ carry B (N-k)=0")&&local.includes("carry C k=0 ∧ carry C (N-k)=0")&&local.includes("carry C (N-1-k)=0 ∧ D k=2*C k"));
  ck("Strictly earlier double/quadruple formulas",local.includes("∀ k,k+1<b →")&&local.includes("carry B (N-1-k)=0 ∧ C k=2*B k ∧ D k=4*B k"));
  ck("Distinct boundary bit and2/6 formula",local.includes("carry B (N-1-(b-1))=1")&&local.includes("C (b-1)=2*B (b-1)+1 ∧ D (b-1)=4*B (b-1)+2"));
  ck("Head cases preserve b=1 versus1<b correlation",local.includes("(b=1 ∧ B 0=1 ∧ C 0=3 ∧ D 0=6)")&&local.includes("(1<b ∧")&&local.includes("(B 0=1 ∧ C 0=2 ∧ D 0=4)")&&local.includes("(B 0=2 ∧ C 0=4 ∧ D 0=8)"));
  ck("Prefix C zero derives from parent's same selected switch",proof.includes("frame.2.2.1 b (Nat.le_refl b) frame.1")&&proof.includes("reflected_zero_prefix C N b"));
  ck("Both first-high minimalities supply low carries",proof.includes("carry_zero_of_low_prefix B b firstB.2.2")&&proof.includes("carry_zero_of_low_prefix C c firstC.2.2"));
  ck("Mirror recurrence uses internally derived indices",R.declaration(s,"reflected_zero_prefix").body.includes("N-1-(N-b+distance)<b")&&R.declaration(s,"reflected_zero_prefix").body.includes("N-b+(b-k)=N-k"));
  ck("Source has no finite table proof replacement",!/\bFin\b|\bdecide\b/.test(R.declaration(s,"low_b_small_c").body));
  ck("Boundary positive head uses admissibility",proof.includes("have headPositive : 0<B 0 := admissibleB.2.1"));
  ck("Actual global theorem invokes parent exactly once",attached.split("original_first_hit_complete31_low_before_high_switch_join hnot").length-1===1);
  ck("Actual original31 and same origin map forwarded",attached.includes("attach origin A P U V W L i dP sameTime data canonical row")&&attached.includes("refine ⟨joined,?_⟩"));
  ck("Same independently selected b/c forwarded",attached.includes("(L+1) b c hB hcB hcC smallD firstB firstC"));
  return{schema:"P196_LOW_HIGH_SMALL_PREFIX_AUTHOR_COMPARISONS_V1",count:checks.length,checks,failed:checks.filter(x=>!x.pass),source_only:true,source_native:0,provider_native:0,historical_suite_replays:0,finite_scalar_suite_runs:0};
}

