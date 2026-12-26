function checkAuthor(I,H){
 const c=I.candidate,checks=[];const ck=(name,ok,evidence)=>checks.push({name,status:ok?"PASS":"FAIL",evidence});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ds(s){const m=Array.from(s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)\b/gm));return m.map((v,i)=>{let end=i+1<m.length?m[i+1].index:s.indexOf("#print axioms",v.index);if(end<0)end=s.length;const text=s.slice(v.index,end).trimEnd();return {name:v[3],private:!!v[1],text};});}
 const current=ds(c.source),original=ds(I.donor.content),map=Object.fromEntries(current.map(d=>[d.name,d]));
 ck("exact_source_pin",same(H.pin(c.source),c.source_pin));
 ck("exact_audit_pin",same(H.pin(c.audit),c.audit_pin));
 ck("exact_accepted_donor_pin",same(H.pin(I.donor.content),I.donor.pin)&&I.donor.api_git_blob===I.donor.pin.git_blob_sha1);
 ck("exact_saved_acceptance_pin",same(H.pin(I.donor_acceptance.content),I.donor_acceptance.pin)&&I.donor_acceptance.api_git_blob===I.donor_acceptance.pin.git_blob_sha1);
 ck("only_foundation_import",same(Array.from(c.source.matchAll(/^import (\S+)$/gm),m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 ck("sole_audit_module_import",same(Array.from(c.audit.matchAll(/^import (\S+)$/gm),m=>m[1]),[c.module]));
 ck("single_namespace",same(Array.from(c.source.matchAll(/^namespace (.+)$/gm),m=>m[1]),[c.module]));
 ck("single_namespace_end",same(Array.from(c.source.matchAll(/^end (.+)$/gm),m=>m[1]),[c.module]));
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){
  ck("source_option:"+option,c.source.includes("set_option "+option+"\n"));
  ck("audit_option:"+option,c.audit.includes("set_option "+option+"\n"));
 }
 ck("nine_declarations",current.length===9&&current.filter(d=>d.private).length===8);
 ck("sole_public_endpoint",same(current.filter(d=>!d.private).map(d=>d.name),[c.name]));
 ck("seven_exact_donors",I.donors.length===7);
 for(const d of I.donors){
  ck("whole_donor_copy:"+d.name,map[d.name].text===d.text&&original.find(x=>x.name===d.name).text===d.text,H.pin(d.text));
  ck("donor_stays_private:"+d.name,map[d.name].private===true);
 }
 ck("whole_source_assembly",c.source===c.header+I.donors.map(d=>d.text).join("\n\n")+"\n\n"+c.scalar+c.publicBlock+c.footer);
 const raw=c.publicBlock.slice(("theorem "+c.name).length,c.publicBlock.indexOf(":="));
 const m=Array.from(c.audit.matchAll(/^example\b/gm));ck("one_complete_audit_example",m.length===1);
 const ar=c.audit.slice(m[0].index+7,c.audit.indexOf(":=",m[0].index));
 ck("raw_type_equality",raw===ar&&raw===c.rawtype,{raw_bytes:H.pin(raw).bytes,trim_bytes:H.pin(raw.trim()).bytes});
 const args=[];let pos=0;while(pos<raw.length){while(pos<raw.length&&/\s/.test(raw[pos]))pos++;if(raw[pos]!=="(")break;let j=pos+1,n=1,col=-1;for(;j<raw.length&&n;j++){if(raw[j]==="(")n++;if(raw[j]===")")n--;if(raw[j]===":"&&n===1&&col<0)col=j;}args.push(...raw.slice(pos+1,col).trim().split(/\s+/));pos=j;}
 ck("nine_explicit_arguments",same(args,["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
 const body=c.audit.slice(c.audit.indexOf(":=",m[0].index)+2,c.audit.indexOf("#print axioms")).trim();
 ck("literal_fqn_audit_application",body===c.fqn+" "+args.join(" "));
 ck("ordered_print_commands",same(Array.from(c.source.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),[c.fqn])&&same(Array.from(c.audit.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),[c.fqn]));
 ck("source_print_inside_namespace",c.source.indexOf("#print axioms "+c.fqn)<c.source.indexOf("\nend "+c.module));
 ck("no_proof_escape",!/\b(sorry|admit|native_decide|unsafe|axiom|implemented_by|extern)\b/.test(c.source+"\n"+c.audit));
 ck("new_scalar_complete_conclusion",c.scalar.includes("NgCell x 0 1 9 l h")&&c.scalar.includes("x = 9+5*l ∧ h = 1")&&c.scalar.includes("refine ⟨?_,?_⟩ <;> omega"));
 ck("new_scalar_diagnostic_only",I.new_scalar.assignments===76&&I.new_scalar.antecedents===2&&I.new_scalar.failures===0&&same(I.new_scalar.solutions.map(x=>[x.x,x.l,x.h]),[[9,0,1],[14,1,1]]));
 ck("growing_outer_exclusion",c.publicBlock.includes("growing_outer_at_most_ten (columnSum r L) L har hg")&&c.publicBlock.includes("(hrcols 0 (by omega)).trans h0"));
 ck("public_width_survives_substitution",c.publicBlock.includes("have hWL : W = L := by\n    simpa only [nextWidth,if_pos hng] using hrwidth.symm\n  subst hWL")&&!c.publicBlock.includes("L = W"));
 ck("same_actual_time_and_width",raw.includes("Canonical (orbit 196 (k-1)) r W")&&raw.includes("Admissible W (columnSum r W)"));
 ck("full_width_and_column_join",raw.includes("nextWidth (columnSum r W) W = W")&&raw.includes("nextColumns (columnSum r W) W i = columnSum d W i"));
 ck("actual_bit_is_low3",c.publicBlock.includes("r,carry (columnSum r W) 3,hb,hr,har"));
 ck("both_low_carry_arms_retained",raw.includes("[7,6,9+5*b]")&&raw.includes("= [0,0,0,b]")&&raw.includes("= [0,0,1,1]"));
 ck("width_five_collision",c.publicBlock.includes("have hind : W-3 = 2 := by omega")&&c.publicBlock.includes("have hbad : carry (columnSum r W) 2 = 1"));
 ck("width_six_correlation",c.publicBlock.includes("have hind : W-3 = 3 := by omega")&&raw.includes("(W = 6 → b = 1)"));
 const a=JSON.parse(I.donor_acceptance.content),module="P196.Actual196NongrowthAdjacency.FiveNineNineIncomingProfile",accepted=a.accepted.find(x=>x.module===module),stages=a.stages.filter(x=>x.module===module);
 ck("saved_acceptance_status",a.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&a.checks_failed===0&&a.full_cohort_native_acceptance===true);
 ck("saved_acceptance_exact_original",a.identity.run_id===51978201218&&a.identity.job_id===160708341596&&a.identity.run_attempt===1);
 ck("accepted_donor_source_identity",accepted.source_sha256===I.donor.pin.sha256&&accepted.source_bytes===I.donor.pin.bytes&&accepted.source_commit===a.identity.head&&accepted.original_source_packet_commit==="2da493a19ff5a40ebb941d0f03260ba879bf63c1");
 ck("accepted_donor_three_stages",stages.length===3&&stages.every(s=>s.status==="PASS")&&same(stages.map(s=>s.kind),["compile","replay","audit"]));
 ck("new_source_not_accepted_donor",c.module!==module&&c.source_pin.sha256!==accepted.source_sha256);
 ck("no_old_execution_or_external_action",Object.entries(I.operations).filter(([k])=>k!=="new_scalar_diagnostic_invocations").every(([,v])=>v===0)&&I.operations.new_scalar_diagnostic_invocations===1);
 return {schema:"p196-fourteen-thirteen-nine-author-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks};
}
