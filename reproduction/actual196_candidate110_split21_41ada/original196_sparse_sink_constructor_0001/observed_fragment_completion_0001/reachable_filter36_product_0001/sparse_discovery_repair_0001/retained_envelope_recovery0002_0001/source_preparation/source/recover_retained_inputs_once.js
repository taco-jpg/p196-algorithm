"use strict";
/*
 * SOURCE ONLY. No call occurred when this boundary was prepared.
 * Root must authenticate this source, the unchanged streaming verifier, the
 * exact descriptor plan, authentic prior closed-failure evidence, and a fresh claim.
 * Only retained Root-owned envelopes are admitted; no external subject read occurs.
 * Function-object identity and readback claims are explicit caller obligations.
 * This boundary does not run a mathematical trial or recreate a constructor.
 */
function makeOriginal196RetainedEnvelopeRecovery(capabilities) {
  const scope = "rootOriginal196SavedInputRecovery0002";
  const previousScope = "rootOriginal196SavedInputRecovery0001";
  const oldTrial = "rootOriginal196ReachableFilter36SparseRepairV8Trial0001";
  const nextTrial = "rootOriginal196ReachableFilter36SparseRepairV8Trial0002";
  const resultIdentity = Object.freeze({bytes:38915452,
    sha256:"99b147de0c3d401a4fd82b0be478607a1f3aaef6f68872602517e973ff1a9187",
    git_blob:"a2ab4b9079001fe7af4ed94fce350bad1d236ffa"});
  const physicalIdentity = Object.freeze({bytes:93758,
    sha256:"de8865837b158a2eb06bc0c634e6a8c73c6f298460bda78f5ac2fac0889a50e0",
    git_blob:"95689103424b6400e1a01219aaee900cfab26aed"});
  const verifierIdentity = Object.freeze({bytes:12822,
    sha256:"f0798e5bd9ef88b0c480a4ab5e92cf620a25b8094a6fff96f478c1ce1279000c",
    git_blob:"1200363d83697c20b41f337379d8e1435e6b755a"});
  const planIdentity = Object.freeze({"bytes":48595,"sha256":"f6ffc31ef8704b4354c0460314d7c7deff8cdbfa3494187a9443d2ba949a2368","git_blob":"93d98aa44aba7f4d86694a1b75ee06ee6e5b8bcc"});
  const priorReceiptIdentity = Object.freeze({"bytes":2355,"sha256":"4185af12717b9659d666360a12865e1a87cf605e6b4ff794271def7aec4f26b9","git_blob":"9fcb4113fc17f08042883a751a0e75ba7ac69e16"});
  const priorDispositionIdentity = Object.freeze({"bytes":5331,"sha256":"9d4acadef02696b28742fb4213540f62ea44bec948966004565545a4c1b83ada","git_blob":"3ba6dc8433c66c77d15b7a41a5c2c45a9b7369fe"});
  const priorReceiptCommit = "f11b18e501f1e62a87fa59b0f5e4ba51a8626a85";
  const priorDispositionCommit = "947df565b3f9c8547affa7ac3f11e840f486564a";
  const hex40 = /^[0-9a-f]{40}$/, hex64 = /^[0-9a-f]{64}$/;
  function need(ok, message) { if (!ok) throw new Error(message); }
  function record(value, keys, name) {
    need(value !== null && typeof value === "object" && !Array.isArray(value), name);
    const proto = Object.getPrototypeOf(value);
    need(proto === Object.prototype || proto === null, name + " prototype");
    const descriptors = Object.getOwnPropertyDescriptors(value);
    const actual = Reflect.ownKeys(descriptors);
    need(actual.length === keys.length &&
      actual.every(x => typeof x === "string" && keys.includes(x)), name + " exact keys");
    for (const key of keys)
      need(Object.hasOwn(descriptors[key], "value"), name + " data properties");
    return value;
  }
  function exactPin(actual, expected, name) {
    record(actual, ["bytes","sha256","git_blob"], name);
    need(actual.bytes === expected.bytes && actual.sha256 === expected.sha256 &&
      actual.git_blob === expected.git_blob, name + " exact pin");
  }
  function frozenDescriptor(d, identity, parts, name) {
    record(d, ["path","bytes","sha256","computed_git_blob","representation",
      "git_blob","parts","semantic_acceptance"], name);
    need(d.bytes === identity.bytes && d.sha256 === identity.sha256 &&
      d.computed_git_blob === identity.git_blob && d.semantic_acceptance === false &&
      Array.isArray(d.parts) && d.parts.length === parts, name + " fixed whole");
    const rows = d.parts.map(p => {
      record(p, ["ordinal","offset","bytes","sha256","git_blob","path"], name + " part");
      return Object.freeze({...p});
    });
    return Object.freeze({...d, parts:Object.freeze(rows)});
  }
  record(capabilities, ["verifier","readRetainedPart","saveProgress","saveRetainedText",
    "saveParseGuard","publishWholeByteReceipt"], "retained-envelope recovery capabilities");
  const verifier = capabilities.verifier;
  need(verifier && typeof verifier.beginFile === "function" &&
    typeof verifier.appendPart === "function" && typeof verifier.finishFile === "function" &&
    typeof verifier.decodeBase64Part === "function" &&
    verifier.limits.part_bytes === 262144 && verifier.limits.parts === 3392 &&
    verifier.limits.whole_bytes === 603979776 && verifier.internal_IO === false &&
    verifier.semantic_acceptance === false, "Exact admitted streaming interface");
  for (const name of ["readRetainedPart","saveProgress","saveRetainedText",
      "saveParseGuard","publishWholeByteReceipt"])
    need(typeof capabilities[name] === "function", name + " caller capability");
  const readRetainedPart = capabilities.readRetainedPart;
  const saveProgress = capabilities.saveProgress;
  const saveRetainedText = capabilities.saveRetainedText;
  const saveParseGuard = capabilities.saveParseGuard;
  const publishWholeByteReceipt = capabilities.publishWholeByteReceipt;
  let entered = false;
  return Object.freeze({
    schema:"p196.original196.retained_envelope_recovery.boundary.v1",
    async recoverRetainedOnce(binding, plan, prior) {
      if (entered) throw new Error("This recovery instance is permanently closed");
      entered = true;
      let phase = "VALIDATION", retainedReads = 0, decodedParts = 0, verifiedParts = 0;
      const retainedTextSaved = {original_result:false,physical:false};
      let resultParse = 0, physicalParse = 0, wholePublication = null;
      let resultText = null, physicalText = null;
      try {
        record(binding, ["schema","status","scope","authorized","attempt",
          "Root_source_adoption_commit","Root_reservation_commit","claim_commit",
          "claim_readback_pass","plan_pin","verifier_source","old_trial_scope",
          "old_trial_status","retained_parsed_objects_survived",
          "historical_original_result_parse_count","historical_physical_parse_count",
          "maximum_recovery_parse_count","new_trial_authorized","automatic_retry",
          "absolute_deadline_epoch_ms","prior_whole_byte_receipt_pin","prior_failure_disposition_pin",
          "previous_recovery_scope","previous_recovery_status","previous_recovery_saved_body_reads",
          "previous_recovery_parse_count","new_external_subject_reads"], "binding");
        need(binding.schema === "p196.root.original196.retained_envelope_recovery.reservation.v1" &&
          binding.status === "ROOT_RESERVED_RETAINED_ENVELOPES_RECOVERY_ONLY" &&
          binding.scope === scope && binding.authorized === true && binding.attempt === 1 &&
          binding.claim_readback_pass === true && binding.old_trial_scope === oldTrial &&
          binding.old_trial_status === "CLOSED_UNUSED_AFTER_RESET" &&
          binding.retained_parsed_objects_survived === false &&
          binding.historical_original_result_parse_count === 1 &&
          binding.historical_physical_parse_count === 1 &&
          binding.new_trial_authorized === false && binding.automatic_retry === false &&
          binding.previous_recovery_scope === previousScope &&
          binding.previous_recovery_status === "REJECTED_RECOVERY_CLOSED" &&
          binding.previous_recovery_saved_body_reads === 150 &&
          binding.new_external_subject_reads === 0,
          "Distinct retained-envelope recovery-only reservation");
        record(binding.previous_recovery_parse_count, ["original_result","physical"], "previous parse counts");
        need(binding.previous_recovery_parse_count.original_result === 0 &&
          binding.previous_recovery_parse_count.physical === 0, "Previous scope parsed neither input");
        exactPin(binding.prior_whole_byte_receipt_pin, priorReceiptIdentity, "prior byte receipt source");
        exactPin(binding.prior_failure_disposition_pin, priorDispositionIdentity, "closed failure source");
        record(prior, ["whole_byte_receipt","closed_failure_disposition"], "authenticated prior evidence");
        const previousBytes = prior.whole_byte_receipt, disposition = prior.closed_failure_disposition;
        need(previousBytes && disposition && previousBytes.scope === previousScope &&
          previousBytes.status === "PASS_TWO_EXACT_PREVIOUSLY_SAVED_INPUTS_BYTES_ONLY" &&
          previousBytes.saved_body_reads === 150 && previousBytes.decoded_parts === 150 &&
          previousBytes.verified_parts === 150 && previousBytes.recovery_parse_count.original_result === 0 &&
          previousBytes.recovery_parse_count.physical === 0 && previousBytes.mathematical_calls === 0 &&
          previousBytes.proof_acceptance === false, "Authentic previous bytes, not previous recovery success");
        for (const [label, identity, parts] of [["original_result",resultIdentity,149],["physical",physicalIdentity,1]]) {
          const previous = previousBytes[label];
          need(previous && previous.status === "PASS_EXACT_WHOLE_BINARY_BYTE_IDENTITY" &&
            previous.bytes === identity.bytes && previous.sha256 === identity.sha256 &&
            previous.computed_git_blob === identity.git_blob &&
            previous.part_count === parts && previous.verified_parts === parts &&
            previous.whole_byte_identity_complete === true && previous.semantic_acceptance === false,
            "Previous exact whole byte identity: " + label);
        }
        need(disposition.schema === "p196.root.saved_input_recovery.closed_readback_failure.v1" &&
          disposition.status === "CLOSED_AFTER_BYTES_BEFORE_ANY_SUBJECT_PARSE" &&
          disposition.scope === previousScope && disposition.result.status === "REJECTED_RECOVERY_CLOSED" &&
          disposition.result.phase === "WHOLE_BYTE_CUSTODY" &&
          disposition.current_recovery_parse_counts.original_result === 0 &&
          disposition.current_recovery_parse_counts.physical === 0 &&
          disposition.retained_raw_tool_envelopes === 150 &&
          disposition.whole_byte_publication.commit === priorReceiptCommit &&
          disposition.whole_byte_readback.status === "PASS" &&
          disposition.publication_writes_all_succeeded === true &&
          disposition.failed_operation === "IMMUTABLE_METADATA_READBACK" &&
          disposition.automatic_retry === false && disposition.scope_reentry === false,
          "Old recovery remains closed after metadata-only readback disposition");
        const priorHistory = Object.freeze({
          scope:previousScope, status:"REJECTED_RECOVERY_CLOSED", saved_body_reads:150,
          recovery_parse_count:Object.freeze({original_result:0,physical:0}),
          byte_receipt_commit:priorReceiptCommit, byte_receipt_pin:priorReceiptIdentity,
          failure_disposition_commit:priorDispositionCommit, failure_disposition_pin:priorDispositionIdentity,
          scope_reentry:false
        });
        const enteredAt = Date.now();
        need(Number.isSafeInteger(enteredAt) && Number.isSafeInteger(binding.absolute_deadline_epoch_ms) &&
          binding.absolute_deadline_epoch_ms > enteredAt &&
          binding.absolute_deadline_epoch_ms <= enteredAt + 600000, "Fresh bounded recovery deadline");
        function beforeDeadline() {
          const now = Date.now();
          need(Number.isSafeInteger(now) && now >= enteredAt && now < binding.absolute_deadline_epoch_ms,
            "Recovery deadline reached or clock moved backward");
        }
        for (const name of ["Root_source_adoption_commit","Root_reservation_commit","claim_commit"])
          need(typeof binding[name] === "string" && hex40.test(binding[name]), name);
        exactPin(binding.plan_pin, planIdentity, "Unchanged authenticated descriptor plan");
        exactPin(binding.verifier_source, verifierIdentity, "streaming source");
        record(binding.maximum_recovery_parse_count, ["original_result","physical"], "parse limits");
        need(binding.maximum_recovery_parse_count.original_result === 1 &&
          binding.maximum_recovery_parse_count.physical === 1, "One parse per exact input");
        record(plan, ["schema","scope","repository","result_publication_commit",
          "result_publication_prefix","result","physical","historical_admission"], "recovery plan");
        need(plan.schema === "p196.original196.saved_input_recovery.plan.v1" &&
          plan.scope === previousScope && plan.repository === "taco-jpg/p196-algorithm" &&
          plan.result_publication_commit === "19828eedf8b946ac3e4e7eeba9819ac7cebcbf80" &&
          plan.result_publication_prefix === "reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/publication_rescue_0001/recovery_results_0001",
          "Exact saved-publication selector");
        const resultDescriptor = frozenDescriptor(plan.result, resultIdentity, 149, "result");
        const physicalDescriptor = frozenDescriptor(plan.physical, physicalIdentity, 1, "physical");
        const historical = record(plan.historical_admission,
          ["root_content_admission_commit","root_content_admission_record",
            "result_whole_custody_commit","result_whole_custody_record",
            "physical_whole_custody_commit","physical_whole_custody_record",
            "canonical_result_admission_record"], "historical admission");
        for (const [name, value] of Object.entries(historical))
          need(typeof value === "string" && hex40.test(value), name);
        const capturedHistorical = Object.freeze({...historical});
        async function readWhole(label, descriptor) {
          let state = verifier.beginFile(descriptor);
          const chunks = [];
          for (const part of descriptor.parts) {
            beforeDeadline();
            retainedReads++;
            need(retainedReads <= 150, "Retained-envelope access cap");
            const locator = Object.freeze({
              repository:plan.repository, input:label,
              publication_commit:label === "original_result" ? plan.result_publication_commit : null,
              publication_path:label === "original_result" ?
                plan.result_publication_prefix + "/" + part.path : null,
              git_blob:part.git_blob, bytes:part.bytes, sha256:part.sha256
            });
            const encoded = await readRetainedPart(locator);
            beforeDeadline();
            record(encoded, ["encoding","data"], "saved part result");
            need(encoded.encoding === "base64" && typeof encoded.data === "string",
              "Exact immutable base64 body required");
            decodedParts++;
            let bytes = verifier.decodeBase64Part(encoded.data, part.bytes);
            const next = verifier.appendPart(descriptor, state, bytes);
            state = next.state;
            verifiedParts++;
            // ASCII is checked on the exact bytes after their part hash passes.
            // Non-ASCII rejects this scope; there is no lossy decoding fallback.
            for (let i = 0; i < bytes.length; i++)
              need(bytes[i] < 128, "Unexpected non-ASCII input; recovery closed");
            const pieces = [];
            for (let i = 0; i < bytes.length; i += 4096)
              pieces.push(String.fromCharCode(...bytes.subarray(i, i + 4096)));
            chunks.push(pieces.join(""));
            bytes = null;
            const progress = {scope, input:label, phase:"EXACT_PART_AND_STREAM_VERIFIED",
              state, receipt:next.receipt, saved_body_reads:0,
              retained_envelope_reads:retainedReads, new_external_subject_reads:0,
              recovery_parse_count:{original_result:resultParse,physical:physicalParse},
              mathematical_calls:0};
            const saved = await saveProgress(progress);
            beforeDeadline();
            need(saved === true, "Caller must preserve exact progress before the next part");
          }
          const receipt = verifier.finishFile(descriptor, state);
          need(receipt.status === "PASS_EXACT_WHOLE_BINARY_BYTE_IDENTITY" &&
            receipt.whole_byte_identity_complete === true &&
            receipt.semantic_acceptance === false, "Complete exact byte receipt");
          const raw = chunks.join("");
          chunks.length = 0;
          need(raw.length === descriptor.bytes, "Whole ASCII length");
          // This capability is synchronous and memory-only. Preserve the exact
          // reconstructed text before any publication await can fail.
          need(saveRetainedText(label, raw, receipt) === true,
            "Caller must preserve verified whole text before publication");
          retainedTextSaved[label] = true;
          return {raw, receipt};
        }
        phase = "RESULT_WHOLE_BYTES";
        const resultBytes = await readWhole("original_result", resultDescriptor);
        resultText = resultBytes.raw;
        phase = "PHYSICAL_WHOLE_BYTES";
        const physicalBytes = await readWhole("physical", physicalDescriptor);
        physicalText = physicalBytes.raw;
        phase = "WHOLE_BYTE_CUSTODY";
        const byteRecord = {
          schema:"p196.original196.retained_envelope_recovery.whole_byte_receipt.v1",
          status:"PASS_TWO_EXACT_PREVIOUSLY_SAVED_INPUTS_BYTES_ONLY",
          scope, Root_reservation_commit:binding.Root_reservation_commit,
          claim_commit:binding.claim_commit, plan_pin:binding.plan_pin,
          verifier_source:verifierIdentity, original_result:resultBytes.receipt,
          physical:physicalBytes.receipt, saved_body_reads:0,
          retained_envelope_reads:retainedReads, new_external_subject_reads:0,
          decoded_parts:decodedParts, verified_parts:verifiedParts,
          previous_recovery:priorHistory, retained_texts_saved:{...retainedTextSaved},
          recovery_parse_count:{original_result:0,physical:0},
          retained_parsed_objects_survived:false, mathematical_calls:0,
          proof_acceptance:false
        };
        beforeDeadline();
        wholePublication = await publishWholeByteReceipt(byteRecord);
        beforeDeadline();
        record(wholePublication,
          ["commit","record_git_blob","record_sha256","record_bytes","readback_pass"],
          "complete byte custody publication");
        need(hex40.test(wholePublication.commit) && hex40.test(wholePublication.record_git_blob) &&
          hex64.test(wholePublication.record_sha256) &&
          Number.isSafeInteger(wholePublication.record_bytes) &&
          wholePublication.record_bytes > 0 && wholePublication.record_bytes <= 65536 &&
          wholePublication.readback_pass === true, "Durable complete bytes before either parse");
        phase = "RESULT_PARSE";
        beforeDeadline();
        need(saveParseGuard("original_result", wholePublication) === true,
          "Distinct original-result parse guard must be closed before entry");
        resultParse = 1; // Counts the attempted parse even if JSON.parse throws.
        const result = JSON.parse(resultText);
        resultText = null;
        beforeDeadline();
        phase = "PHYSICAL_PARSE";
        need(saveParseGuard("physical", wholePublication) === true,
          "Distinct physical parse guard must be closed before entry");
        physicalParse = 1;
        const physical = JSON.parse(physicalText);
        physicalText = null;
        beforeDeadline();
        need(result !== null && typeof result === "object" && !Array.isArray(result) &&
          physical !== null && typeof physical === "object" && !Array.isArray(physical),
          "Two recovered object records");
        const receipt = {
          schema:"p196.original196.retained_envelope_recovery.parse_receipt.v1",
          status:"PASS_EXACT_RECOVERED_OBJECTS_NO_MATHEMATICAL_ACCEPTANCE",
          scope, next_trial_scope:nextTrial,
          Root_source_adoption_commit:binding.Root_source_adoption_commit,
          Root_reservation_commit:binding.Root_reservation_commit,
          claim_commit:binding.claim_commit, whole_byte_custody:wholePublication,
          result_identity:resultIdentity, physical_identity:physicalIdentity,
          historical_original_result_parse_count:1, historical_physical_parse_count:1,
          recovery_parse_count:{original_result:resultParse,physical:physicalParse},
          retained_parsed_objects_survived:false,
          old_trial_scope:oldTrial, old_trial_status:"CLOSED_UNUSED_AFTER_RESET",
          saved_body_reads:0, retained_envelope_reads:retainedReads, new_external_subject_reads:0,
          decoded_parts:decodedParts, verified_parts:verifiedParts,
          previous_recovery:priorHistory, retained_texts_saved:{...retainedTextSaved},
          prior_canonical_admission:capturedHistorical.canonical_result_admission_record,
          canonical_reserializations:0, constructor_calls:0, trial_calls:0,
          old_decoder_calls:0, original_provider_calls:0, proof_acceptance:false
        };
        return {status:receipt.status, scope_closed:true, receipt,
          historical_admission:capturedHistorical, result, physical};
      } catch (error) {
        resultText = null; physicalText = null;
        return {status:"REJECTED_RECOVERY_CLOSED", scope, scope_closed:true,
          automatic_retry:false, phase,
          failure:{name:String(error?.name || "Error").slice(0,128),
            message:String(error?.message || error).slice(0,2048)},
          saved_body_reads:0, retained_envelope_reads:retainedReads, new_external_subject_reads:0,
          decoded_parts:decodedParts, verified_parts:verifiedParts,
          recovery_parse_count:{original_result:resultParse,physical:physicalParse},
          whole_byte_custody:wholePublication, result:null, physical:null,
          retained_texts_saved:{...retainedTextSaved}, previous_recovery_scope:previousScope,
          trial_calls:0, constructor_calls:0, proof_acceptance:false};
      }
    }
  });
}
