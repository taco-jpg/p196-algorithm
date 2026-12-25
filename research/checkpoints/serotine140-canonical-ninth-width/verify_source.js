function verifyCanonicalNinthWidth(input,pin) {
  const checks=[];function check(name,condition){checks.push({name,pass:!!condition});if(!condition)throw Error(name);}
  const {source,audit,full,args,cfg,provider,api,foundation,fields,overlap}=input;
  const fqn=cfg.module+"."+cfg.endpoint;
  check("one exact logical import",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify([cfg.provider_module]));
  check("paired audit imports only the new module",JSON.stringify([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify([cfg.module]));
  check("exact source full public type",source.includes("theorem "+cfg.endpoint+full+":= by\n"));
  check("exact imported full public type",audit.includes("example"+full+":=\n"));
  check("raw full type 655 bytes",pin(full).bytes===655);
  check("trimmed full type 649 bytes",pin(full.trim()).bytes===649);
  check("original caller block exact",args===api.original_argument_block.framed_text&&pin(args).bytes===622&&pin(args).sha256==="5f1ec00b3eb245354ac48a0992a3e734bcea4068dfab35637d153166c8be3dde");
  check("exact original eight public binders",JSON.stringify([...args.matchAll(/^    \((\w+) :/gm)].map(m=>m[1]))===JSON.stringify(["T","hT","hcanonical","hclock","hheads","hterminal"])&&args.includes("(D : Nat → Nat → Nat) (W : Nat → Nat)"));
  check("no added caller premise",full===args+" :\n    16 ≤ W 0 ∧ W 0 ≠ 17 ");
  check("one public and one private theorem",source.match(/^theorem /gm).length===1&&source.match(/^private theorem /gm).length===1);
  check("source full qualified axiom command",source.split("#print axioms "+fqn).length-1===1);
  check("audit full qualified axiom command",audit.split("#print axioms "+fqn).length-1===1);
  check("audit applies all eight arguments in order",audit.includes(fqn+"\n    T D W hT hcanonical hclock hheads hterminal"));
  check("no holes or native evaluation",!/\b(?:sorry|admit|native_decide|unsafe)\b|#eval|\baxiom\s/.test(source+"\n"+audit));
  check("standard options preserved",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)&&audit.includes(x)&&provider[0].content.includes(x)));
  check("public composition has no omega",!input.publicBody.includes("omega"));
  check("same original canonical witness",input.publicBody.includes("have hc0 : Canonical (orbit 196 (T - 9)) (D 0) (W 0)")&&input.publicBody.includes("hcanonical ⟨0, by decide⟩"));
  check("both original heads from SAME row zero",input.publicBody.includes("(hheads ⟨0, by decide⟩).1")&&input.publicBody.includes("(hheads ⟨0, by decide⟩).2"));
  check("new profile called once with exact eight callers",input.publicBody.split(".actual196_nine_step_surviving_ninth_profile\n      T D W hT hcanonical hclock hheads hterminal").length-1===1);
  check("sixth coefficient supplied by retained existing endpoint",input.publicBody.includes(".actual196_nine_step_surviving_fifth_tuple_and_incoming_cuts\n      T D W hT hcanonical hclock hheads hterminal).2.2.2.1"));
  check("width and sixth through eighth indices use exact profile projections",input.publicBody.includes("hc0 hprofile.1 hs0 hs1 hs5\n    hprofile.2.1 hprofile.2.2.1 hprofile.2.2.2.1"));
  for(const name of ["actual196_nine_step_surviving_ninth_profile","actual196_nine_step_surviving_fifth_tuple_and_incoming_cuts"]){
    const q=cfg.provider_module+"."+name,type=api.raw_full_types[q];
    check("actual provider public declaration "+name,provider[0].content.includes("theorem "+name+type+":= by"));
    check("provider original caller block "+name,type.startsWith(args+" :\n"));
  }
  const p=api.full_public_types[cfg.provider_module+".actual196_nine_step_surviving_ninth_profile"];
  check("provider first four fields match extracted width and columns",p.includes("9 ≤ W 0 ∧ C 0 6 = 9 ∧ C 0 7 = 9 ∧ C 0 8 = 9 ∧"));
  const old=api.full_public_types[cfg.provider_module+".actual196_nine_step_surviving_fifth_tuple_and_incoming_cuts"];
  check("provider retained sixth-one position",old.endsWith("columnSum (D 0) (W 0) 2 = 9 ∧\n    columnSum (D 0) (W 0) 5 = 1 ∧\n    carry (columnSum (D 0) (W 0)) (W 0 - 6) = 1"));
  for(const [name,text]of Object.entries(fields))check("actual Foundation API "+name,foundation.content.includes(text));
  check("accepted Foundation exact source identity",foundation.pin.bytes===218799&&foundation.pin.sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"&&foundation.pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  check("canonical provider supplies actual admissibility",source.includes("NormalizationBridge.canonical_admissible n d L hc"));
  check("five existing reflection-field applications",input.helper.split("ha.2.2.2.1 ").length-1===5);
  check("three existing parity-field applications",input.helper.split("ha.2.2.2.2 ").length-1===3);
  check("no arbitrary PairSums parameter",!source.includes("PairSums")&&input.helper.includes("(hc : Canonical n d L)"));
  const prefix=[7,4,9,9,9,1,9,9,9];
  for(const c of overlap){
    check("inside actual width "+c.width,c.index<c.width&&c.index>=0);
    check("Lean exclusion case "+c.width,input.helper.includes("have h"+c.width+" : L ≠ "+c.width+" := by"));
    if(c.kind==="reflection"){
      check("reflection index arithmetic "+c.width,c.width-1-c.index===c.mirror);
      check("contradictory SAME prefix values "+c.width,prefix[c.index]===c.left&&prefix[c.mirror]===c.right&&c.left!==c.right);
    }else{
      check("center index arithmetic "+c.width,2*c.index+1===c.width);
      check("odd genuine center contradiction "+c.width,prefix[c.index]===c.coefficient&&c.coefficient%2===1);
    }
  }
  check("all widths 9 through 15 excluded",JSON.stringify(overlap.filter(x=>x.width<16).map(x=>x.width))===JSON.stringify([9,10,11,12,13,14,15]));
  check("width17 separately excluded",overlap.filter(x=>x.width===17).length===1);
  check("width16 not excluded or asserted realized",!input.helper.includes("have h16 : L ≠ 16"));
  check("final natural-order and separate17 proof",input.helper.includes("exact ⟨by omega, h17⟩"));
  return {schema:"p196-canonical-ninth-width-author-static-checks-v1",status:"SOURCE_STATIC_PASS_NATIVE_PENDING",checks_passed:checks.length,checks_failed:0,checks,native_acceptance:false,native_commands:0,proof_replays:0,artifact_requests:0,scope:"Literal source/API/argument identities and eight explicit reflection-center cases only. No Lean compilation or axiom output is asserted."};
}
