/* Fresh bounded DATA admission only; no old scope or mathematical entry. */
function makeOriginal196RecurrentPermutationInputAdmission(caps,plan) {
  "use strict";
  const SCOPE="rootOriginal196RecurrentPermutationInputAdmission0001";
  const PLAN_PIN={"bytes":3599,"sha256":"5fca8284690e53885012b58660c19249821a2466823411b77c2c4dff90569ec2","git_blob":"880a7dbb7a35bda83a5469daecd4be1528fdd353"};

  const HEX40=/^[0-9a-f]{40}$/;
  function need(x,m){if(!x)throw new Error(m);}
  function samePin(a,b){return a && b && a.bytes===b.bytes &&
    a.sha256===b.sha256 && a.git_blob===b.git_blob;}
  need(caps && ["describeText","readWhole","saveRetained","publishReadback","now"].every(
    k=>typeof caps[k]==="function"),"Exact reviewed caller capabilities");
  need(samePin(caps.describeText(JSON.stringify(plan,null,2)+"\n"),PLAN_PIN),
    "Exact frozen input plan");
  let entered=false;
  return Object.freeze({
    schema:"p196.original196.recurrent_permutation.input_admission_program.v1",
    async runOnce(binding){
      if(entered)throw new Error("This input admission instance is permanently closed");
      entered=true;
      const counts={immutable_reads_attempted:0,immutable_reads_completed:0,
        whole_identities_verified:0,payload_parse_attempts:0,payload_parses_completed:0,
        metadata_publication_attempts:0,metadata_publications_completed:0,
        old_scope_entries:0,trial_calls:0,numeric_supplier_calls:0,Lean_calls:0};
      const byPath=Object.create(null), parsed=Object.create(null), parseCounts=Object.create(null);
      const saved=[],progress=[],scope=SCOPE;
      let phase="PREENTRY",wholePublication=null,finalPublication=null,lastTime=null;
      function save(name,value){caps.saveRetained(name,value);}
      function remember(){save("progress",{scope,phase,counts:{...counts},
        parse_counts:{...parseCounts},wholePublication,finalPublication,closed:true});}
      function clock(){
        const t=caps.now();
        need(Number.isSafeInteger(t) && (lastTime===null||t>=lastTime),
          "Monotone usable wall clock");
        need(t<binding.absolute_deadline_epoch_ms,"Fresh input-admission deadline reached");
        lastTime=t;return t;
      }
      async function publish(name,files,aliases){
        need(counts.metadata_publication_attempts<plan.limits.metadata_publications,
          "Bounded metadata publication allowance");
        const expected=Object.entries(files).map(([path,raw])=>({path,...caps.describeText(raw)}));
        for(const a of aliases)expected.push({...a});
        counts.metadata_publication_attempts++;remember();
        save("publication_intent_"+name,{name,expected,automatic_retry:false});
        const got=await caps.publishReadback(name,files,aliases);
        save("publication_result_"+name,got);
        need(got && got.status==="PASS_EXACT_IMMUTABLE_READBACK" &&
          HEX40.test(got.commit) && HEX40.test(got.tree) &&
          Array.isArray(got.records) && got.records.length===expected.length,
          "Complete immutable metadata readback");
        const seen=new Set();
        for(const r of got.records){
          need(!seen.has(r.path),"Unique publication path");seen.add(r.path);
          const e=expected.find(x=>x.path===r.path);
          need(e && samePin(r,e),"Exact readback body identity");
        }
        need(expected.every(x=>seen.has(x.path)),"All declared paths read back");
        counts.metadata_publications_completed++;remember();clock();
        return got;
      }
      try{
        const started=caps.now();
        need(binding && binding.schema==="p196.original196.recurrent_permutation.input_admission_binding.v1" &&
          binding.scope===SCOPE &&
          binding.status==="ROOT_RESERVED_ONCE_RECURRENT_PERMUTATION_DATA_ADMISSION" &&
          HEX40.test(binding.Root_reservation_commit) && HEX40.test(binding.preentry_commit) &&
          binding.preentry_readback_pass===true && binding.external_termination_armed===true &&
          Number.isSafeInteger(binding.absolute_deadline_epoch_ms) &&
          binding.absolute_deadline_epoch_ms>started &&
          binding.absolute_deadline_epoch_ms-started<=plan.limits.outer_deadline_ms &&
          samePin(binding.plan,PLAN_PIN) && binding.immutable_read_limit===4 &&
          binding.payload_parse_limit===4 && binding.trial_call_limit===0 &&
          binding.old_scope_reentry===false,"Exact current separate reservation");
        save("binding",binding);remember();clock();
        phase="WHOLE_BYTES";remember();
        let aggregate=0;
        for(let i=0;i<plan.immutable_inputs.length;i++){
          clock();
          const wanted=plan.immutable_inputs[i];
          need(wanted.ordinal===i+1 && wanted.read_limit===1 && wanted.parse_limit===1 &&
            counts.immutable_reads_attempted===i,"Exact ordered read guard");
          counts.immutable_reads_attempted++;remember();
          save("read_intent_"+i,{...wanted,closed_before_call:true});
          const got=await caps.readWhole(wanted);
          save("raw_tool_envelope_"+i,got);
          need(got && typeof got.raw==="string","Complete immutable input text");
          save("raw_text_"+i,got.raw);
          counts.immutable_reads_completed++;remember();
          const actual=caps.describeText(got.raw);
          need(samePin(actual,wanted) && actual.bytes<=plan.limits.per_file_bytes,
            "Whole pinned input byte identity");
          aggregate+=actual.bytes;
          need(aggregate<=plan.limits.aggregate_bytes,"Aggregate exact input bound");
          byPath[wanted.path]=got.raw;
          counts.whole_identities_verified++;
          const row={ordinal:i+1,path:wanted.path,...actual,whole_verified:true};
          progress.push(row);saved.push({path:"inputs/"+wanted.path,...actual});
          save("byte_progress_"+i,row);remember();clock();
        }
        need(aggregate===plan.limits.aggregate_bytes && counts.whole_identities_verified===4,
          "All four exact whole inputs precede parsing");
        phase="WHOLE_BYTE_CUSTODY";remember();
        const wholeReceipt={
          schema:"p196.original196.recurrent_permutation.whole_input_custody.v1",
          scope,status:"PASS_FOUR_WHOLE_BYTE_IDENTITIES_BEFORE_ANY_PARSE",
          plan:PLAN_PIN,input_DATA_publication:plan.input_DATA_publication,
          inputs:progress,aggregate_bytes:aggregate,current_counts:{...counts},
          payload_parse_attempts:0,semantic_acceptance:false
        };
        const wholeRaw=JSON.stringify(wholeReceipt,null,2)+"\n";
        save("whole_input_receipt",wholeReceipt);
        wholePublication=await publish("whole_input_custody",
          {"whole_input_receipt.json":wholeRaw},saved);
        phase="SINGLE_PARSES";remember();
        for(let i=0;i<plan.immutable_inputs.length;i++){
          clock();
          const wanted=plan.immutable_inputs[i];
          need(!Object.hasOwn(parseCounts,wanted.path),"One fresh parse guard");
          parseCounts[wanted.path]=0;counts.payload_parse_attempts++;remember();
          save("parse_intent_"+i,{path:wanted.path,wholePublication,
            closed_before_call:true,attempt:1});
          const value=JSON.parse(byPath[wanted.path]);
          save("parsed_value_"+i,value);
          parseCounts[wanted.path]=1;counts.payload_parses_completed++;remember();
          if(wanted.path!=="physical.json")
            need(JSON.stringify(value)+"\n"===byPath[wanted.path],
              "Exact saved DATA serialization; duplicate keys rejected");
          parsed[wanted.path]=value;remember();
        }
        need(counts.payload_parse_attempts===4 && counts.payload_parses_completed===4,
          "One parse of each current whole file");
        phase="PARSED_ADMISSION";remember();
        const receipt={
          schema:"p196.original196.recurrent_permutation.parsed_input_receipt.v1",
          scope,status:"PASS_FOUR_WHOLE_VERIFIED_ONCE_PARSED_INPUTS",
          data_publication:plan.input_DATA_publication,wholePublication,
          inputs:progress,input_parse_counts:{...parseCounts},
          current_counts:{...counts},payload_scope_closed:true,
          mathematical_check_performed:false,semantic_acceptance:false,
          trial_calls:0,old_scope_entries:0
        };
        const receiptRaw=JSON.stringify(receipt,null,2)+"\n";
        save("parsed_admission_receipt",receipt);
        finalPublication=await publish("parsed_input_admission",
          {"parsed_input_receipt.json":receiptRaw},[]);
        const receiptPin=caps.describeText(receiptRaw);
        const admission=Object.freeze({
          schema:"p196.original196.recurrent_permutation.parsed_data_admission.v1",
          kind:"ROOT_OWNED_WHOLE_VERIFIED_ONCE_PARSED_DATA",scope:SCOPE,
          Root_admission_commit:finalPublication.commit,Root_admission_record:receiptPin,
          data_publication:plan.input_DATA_publication,
          files:plan.immutable_inputs.map(x=>({path:x.path,
            identity:{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob},
            value:parsed[x.path]})),
          input_parse_counts:{...parseCounts},whole_identity_verified:true,
          no_input_mutation:true,semantic_acceptance:false
        });
        phase="CLOSED_PASS";save("accepted_admission",admission);remember();
        return Object.freeze({status:"PASS_CURRENT_DATA_ADMISSION_ONLY",
          wholePublication,finalPublication,receipt:receiptPin,admission,
          counts:{...counts},subject_calls:0});
      }catch(error){
        phase="CLOSED_FAILURE";
        save("failure",{scope,phase,message:String(error&&error.message||error),
          counts:{...counts},parse_counts:{...parseCounts},
          retained_texts_preserved:true,retained_parsed_values_preserved:true,
          automatic_retry:false,old_scope_reentry:false,
          wholePublication,finalPublication,semantic_acceptance:false});
        remember();throw error;
      }
    }
  });
}
