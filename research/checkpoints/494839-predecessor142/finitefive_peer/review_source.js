function reviewFiveCarrySource(file, rows, H, extract) {
  const checks=[], identities=[], partitions=[], trees=[];
  const check=(ok,id,details)=>{checks.push({id,pass:!!ok,...(details===undefined?{}:{details})});if(!ok)throw Error(id);};
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const compact=s=>s.replace(/\s+/g," ").trim();
  const ns="W20ScalarT240.Terminal22FiveCarryCut";
  const prefix="P196.W20ScalarT240.Terminal22FiveCarryCut";
  const name=file.module.slice(prefix.length), source=file.text, ds=extract(source);
  check(equal(H.pin(source),file.pin),"source_identity");
  check(!/\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(source.replace(/#print axioms/g,"")),"no_unreviewed_proof_shortcut");
  const imports=name==="Guards"?["P196.W20ScalarT240.CarryTaggedPrefixTransport","P196.W20ScalarT240.Terminal22N12OneCoefficientRestrictionGuards"]:
    name==="Seeds"?[prefix+"Guards"]:
    name.startsWith("Tree")?[prefix+"Guards"]:
    [prefix+(name==="Step22"?"Seeds":"Tree"+Number(name.slice(4))),prefix+"Tree"+(Number(name.slice(4))+1)];
  const header=imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership CarryTaggedPrefixTransport\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n";
  check(source.startsWith(header),"complete_header");
  check(source.endsWith("\nend "+ns+"\n"),"complete_namespace_end");
  const byName=new Map(ds.map(d=>[d.name,d]));
  const decl=(n,kind,type,body)=>{
    const d=byName.get(n);check(!!d,"declaration_present:"+n);check(d.kind===kind,"declaration_kind:"+n);
    if(type!==null)check(compact(d.type)===compact(type),"whole_type:"+n);
    if(body!==null)check(d.body===body,"whole_body:"+n);
    return d;
  };
  let expectedNames=[], expectedPrints=[];
  if(name==="Guards"){
    expectedNames=["targetGuard","members_selectTree"];expectedPrints=["members_selectTree"];
    decl("targetGuard","def","def targetGuard (s : Nat) (q : List Nat) : Bool","Terminal22N12OneCoefficientRestriction.restrictionGuard s q");
    decl("members_selectTree","theorem","theorem members_selectTree (c : Nat) (zero one : PrefixTree) : members (selectTree c zero one)=selectRows c (members zero) (members one)",
      "by\n  by_cases h : c=0\n  · simp only [selectTree,selectRows,if_pos h]\n  · simp only [selectTree,selectRows,if_neg h]");
  } else if(name==="Seeds"){
    expectedNames=["badParameters","seed","badSeeds","pAt22_0","pAt22_1","seed_mem"];expectedPrints=["seed_mem"];
    const p=decl("badParameters","def","def badParameters : List (Nat × Nat × Nat × Nat)",null);
    check(p.body==="[(10,0,13,11),(10,1,2,8),(10,1,2,9),(10,1,3,9),(14,1,4,2)]","exact_five_parameters");
    decl("seed","def","def seed (V K x y : Nat) : List Nat","[18,11,6,13,16,15,9,7,5+(V+K)/10,(V+1)%10+(V+K)%10,x,y]");
    const seeds=decl("badSeeds","def","def badSeeds : List (List Nat)",null);
    check(equal(JSON.parse(seeds.body),rows[22][0]),"all_seed_literals_carry0");
    check(equal(JSON.parse(seeds.body),rows[22][1]),"all_seed_literals_carry1");
    decl("pAt22_0","def","def pAt22_0 : List (List Nat)","badSeeds");
    decl("pAt22_1","def","def pAt22_1 : List (List Nat)","badSeeds");
    decl("seed_mem","theorem","theorem seed_mem (V K x y : Nat) (h : (V,K,x,y)∈badParameters) : seed V K x y∈badSeeds",
      "by\n  have mapped : badSeeds=badParameters.map (fun p => seed p.1 p.2.1 p.2.2.1 p.2.2.2) := by rfl\n  rw [mapped]\n  exact List.mem_map.mpr ⟨(V,K,x,y),h,rfl⟩");
  } else if(name.startsWith("Tree")){
    const s=Number(name.slice(4));
    function readTree(text){
      let i=0,nodes=0,balance=true;
      const space=()=>{while(/\s/.test(text[i]??"")&&i<text.length)i++;};
      const word=w=>{space();if(!text.startsWith(w,i))throw Error("tree_token:"+w+":"+i);i+=w.length;};
      const parse=()=>{
        space();if(text.startsWith(".empty",i)){i+=6;return[];}
        word("(");word(".node");const l=parse();space();const start=i;
        if(text[i]!=="[")throw Error("tree_row:"+i);
        const end=text.indexOf("]",i);if(end<0)throw Error("tree_row_end");
        const row=JSON.parse(text.slice(start,end+1));i=end+1;
        if(!Array.isArray(row)||!row.every(x=>Number.isInteger(x)&&x>=0&&x<=18))throw Error("tree_row_bounds");
        const r=parse();word(")");nodes++;
        if(l.length!==Math.floor((l.length+1+r.length)/2))balance=false;
        return l.concat([row],r);
      };
      const values=parse();space();if(i!==text.length)throw Error("tree_unread_suffix");
      return{values,nodes,balance};
    }
    for(let c=0;c<2;c++){
      const tn="pTree"+s+"_"+c,an="pAt"+s+"_"+c;expectedNames.push(tn,an);
      const d=decl(tn,"def","def "+tn+" : PrefixTree",null),parsed=readTree(d.body);
      check(equal(parsed.values,rows[s][c]),"whole_tree_inorder:"+tn);
      check(parsed.nodes===rows[s][c].length,"tree_node_count:"+tn);
      check(parsed.balance,"all_literal_nodes_balanced:"+tn);
      decl(an,"def","def "+an+" : List (List Nat)","members "+tn);
      trees.push({phase:s,carry:c,name:tn,node_count:parsed.nodes,rows:parsed.values,rows_pin:H.pin(JSON.stringify(parsed.values)),tree_body_pin:d.body_pin});
    }
    if(s===45)check(ds.filter(d=>d.name.startsWith("pTree")).every(d=>d.body===".empty"),"both_phase45_empty");
  } else if(name.startsWith("Step")){
    const s=Number(name.slice(4)), names=[[],[]];
    for(let c=0;c<2;c++){
      const sourceRows=rows[s][c];check(sourceRows.length>0,"source_side_nonempty:"+c);
      for(let start=0;start<sourceRows.length;start+=16){
        const pn="part"+s+"_"+c+"_"+String(start/16).padStart(3,"0"),ln=pn+"_step";
        names[c].push(pn);expectedNames.push(pn,ln);
        const p=decl(pn,"def","private def "+pn+" : List (List Nat)",null);
        const literal=JSON.parse(p.body),wanted=sourceRows.slice(start,start+16);
        check(equal(literal,wanted),"exact_saved_partition:"+pn);
        check(literal.length>0&&literal.length<=16,"bounded_partition:"+pn);
        decl(ln,"theorem","private theorem "+ln+" : taggedStepClaim "+s+" "+(c===0?pn:"[]")+" "+(c===1?pn:"[]")+" pTree"+(s+1)+"_0 pTree"+(s+1)+"_1 (targetGuard "+(s+1)+")",
          "by\n  unfold taggedStepClaim\n  decide +kernel");
        partitions.push({phase:s,carry:c,name:pn,start,count:literal.length,literal_rows:literal,literal_pin:H.pin(JSON.stringify(literal)),definition_full_pin:p.full_pin,claim_type_pin:byName.get(ln).type_pin,claim_body_pin:byName.get(ln).body_pin});
      }
    }
    const joinAppend=xs=>xs.reduceRight((acc,x)=>acc?x+" ++ ("+acc+")":x,"");
    const joinAnd=xs=>xs.reduceRight((acc,x)=>acc?"And.intro ("+x+") ("+acc+")":x,"");
    let proof="by\n  intro c d\n  by_cases hc : c.val=0\n";
    for(let c=0;c<2;c++){
      const flag=c===0?"if_pos":"if_neg";
      proof+="  · have partition : pAt"+s+"_"+c+"="+joinAppend(names[c])+" := by rfl\n"+
        "    simp only [selectRows,"+flag+" hc,partition,List.all_append,Bool.and_eq_true]\n"+
        "    exact "+joinAnd(names[c].map(p=>"by simpa only [selectRows,"+flag+" hc] using ("+p+"_step c d)"))+"\n";
    }
    const sn="step"+s;expectedNames.push(sn);expectedPrints=[sn];
    decl(sn,"theorem","theorem "+sn+" : taggedStepClaim "+s+" pAt"+s+"_0 pAt"+s+"_1 pTree"+(s+1)+"_0 pTree"+(s+1)+"_1 (targetGuard "+(s+1)+")",proof.trimEnd());
  } else throw Error("unknown_source_kind:"+name);
  check(equal(ds.map(d=>d.name),expectedNames),"all_declarations_exact_order");
  const printNames=[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  check(equal(printNames,expectedPrints),"all_axiom_commands_exact");
  let residue=source.slice(header.length).replace("\nend "+ns+"\n","");
  for(const d of ds){
    check(residue.includes(d.full),"complete_declaration_coverage:"+d.name);
    residue=residue.replace(d.full,"");
    identities.push({module:file.module,source:file.pin,name:d.name,kind:d.kind,full:d.full,type:d.type,full_pin:d.full_pin,type_pin:d.type_pin,body_pin:d.body_pin});
  }
  for(const p of expectedPrints)residue=residue.replace("#print axioms "+p,"");
  check(residue.trim()==="","whole_source_coverage_no_extra_commands");
  return{schema:"p196-five-carry-single-source-comparison-v1",status:"PASS_TEXT_ONLY_NOT_INVOKED",module:file.module,source:file.pin,checks,check_count:checks.length,declarations:identities,partitions,trees,prints:expectedPrints,subject_invocations:0};
}