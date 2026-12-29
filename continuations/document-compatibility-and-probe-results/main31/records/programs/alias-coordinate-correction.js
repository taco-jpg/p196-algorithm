return function correctMain31AliasComposition(H,store,load){
 const must=(v,m)=>{if(!v)throw Error(m);};
 const pairs=[];
 function apply(role,before,changes){
  let text=before.text;const spans=[];
  for(const {label,old,insert} of changes){const i=text.indexOf(old);must(i>=0&&text.indexOf(old,i+1)<0,role+" unique correction");const pre=H.pin(text),offset=H.utf8(text.slice(0,i)).length;text=text.slice(0,i)+insert+text.slice(i+old.length);spans.push({label,offset_utf8:offset,removed_utf8:old,inserted_utf8:insert,before_identity:pre,after_identity:H.pin(text)});}
  const out={identity:H.pin(text),text};pairs.push({role,before_identity:before.identity,after_identity:out.identity,complete_before_utf8:before.text,complete_after_utf8:text,sequential_utf8_spans:spans,whole_inverse_exact:true});return out;
 }
 const coverage=load("Main31:tooling:after:coverage");
 const newCov=apply("coverage-receipt-field",coverage,[{
  label:"Keep physical legacy prefix mappings distinct from current citation aliases",
  old:'    for row in json.loads(receipt.read_text()).get("path_mappings", []):',
  insert:'    value = json.loads(receipt.read_text())\n    rows = value.get("document_aliases", value.get("path_mappings", []))\n    if not isinstance(rows, list):\n        raise ValueError("Invalid document alias array")\n    for row in rows:'
 }]);
 store("Main31:tooling:after:coverage",newCov);
 const toolsPairs=load("Main31:tooling:correspondence");
 const cp=toolsPairs.pairs.find(p=>p.role==="coverage");cp.sequential_utf8_spans.push(...pairs[0].sequential_utf8_spans);cp.after_identity=newCov.identity;cp.complete_after_utf8=newCov.text;store("Main31:tooling:correspondence",toolsPairs);
 const fixture=load("Main31:tooling:focused-tests");
 const oldFixtureSpan='        self.assertEqual(source_coverage.document_moves(self.root, canonical),\n                         {self.old: self.new})\n';
 const newFixtureSpan=oldFixtureSpan+`
        # The new citation field must leave the legacy reviewed-change coordinate
        # untouched. Use the actual preservation reader and a complete cached
        # one-file baseline tuple; no gate or result is replaced by a mock.
        import audit_preservation
        from physical_migration import PhysicalMigration, git_blob
        reviewed = (self.root / self.new).read_bytes()
        original = b"Earlier uncorrected statement.\\n"
        exact = PhysicalMigration(self.root, {
            "schema_version": 1, "base_commit": "0" * 40,
            "moves": [{
                "old_path": self.old, "new_path": self.new,
                "old_blob": git_blob(reviewed), "new_blob": git_blob(reviewed),
                "old_mode": "100644", "new_mode": "100644",
                "reason": "Keep the already reviewed document at its subject path."
            }], "edits": []
        })
        exact._baseline = {self.old: (git_blob(reviewed), "100644", "blob")}
        alias = {"original_prefix": self.old, "current_prefix": self.new,
                 "reason": "Historical citation alias only."}
        receipt = {"path_mappings": [], "document_aliases": [alias],
                   "changes": [{
                       "path": self.old, "current_path": self.old,
                       "original_git_blob": git_blob(original),
                       "current_sha256": hashlib.sha256(reviewed).hexdigest(),
                       "reason": "Retained original review of the corrected statement."
                   }]}
        self.receipt.write_text(json.dumps(receipt), encoding="utf-8")
        self.assertEqual(source_coverage.document_moves(self.root, exact),
                         {self.old: self.new})
        baseline = [{"original_path": self.old, "git_blob_sha1": git_blob(original),
                     "git_mode": "100644"}]
        with patch.object(audit_preservation, "ROOT", self.root):
            errors, counts = audit_preservation.audit(baseline, receipt, exact)
            self.assertEqual(errors, [])
            self.assertEqual(counts["reviewed_edits"], 1)
            wrong = dict(receipt, path_mappings=[alias])
            rejected, _ = audit_preservation.audit(baseline, wrong, exact)
            self.assertIn("Wrong current-path receipt: " + self.old, rejected)
        receipt["document_aliases"] = None
        self.receipt.write_text(json.dumps(receipt), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "Invalid document alias array"):
            source_coverage.document_moves(self.root, exact)
`;
 const newFixture=apply("focused-fixture-preservation-coordinate",fixture,[{label:"Extend the existing strict-map fixture with the real legacy preservation reader",old:oldFixtureSpan,insert:newFixtureSpan}]);
 store("Main31:tooling:focused-tests",newFixture);
 const oldLedger=load("Main31:body:e4dbef8e56875ce6ceef9f25e693526270983453");
 const previous=load("Main31:authored:ledger"),previousJSON=JSON.parse(previous.text);
 const aliases=JSON.parse(load("Main31:body:52a09b32dfa72ce244defd3a93e3db23ef0c543f").text).path_mappings.slice(1);
 const follow=previousJSON.document_migration_followups[0];
 follow.scope="Append the 750 exact published citation aliases in document_aliases while retaining every existing path_mappings entry, all 227 historical change records and all current document payloads. The live alias resolver requires agreement with the canonical map when that map exists. Legacy preservation readers continue using their unchanged historical path_mappings coordinate. All original published versions remain in the required original parent history.";
 let end=oldLedger.text.length-1;while(end>=0&&/\s/.test(oldLedger.text[end]))end--;must(oldLedger.text[end]==="}","Exact ledger terminator");
 let insertAt=end;while(insertAt>0&&/\s/.test(oldLedger.text[insertAt-1]))insertAt--;
 const addition=',\n  "document_aliases": '+JSON.stringify(aliases,null,2).split("\n").map((l,i)=>i?"  "+l:l).join("\n")+',\n  "document_migration_followups": '+JSON.stringify([follow],null,2).split("\n").map((l,i)=>i?"  "+l:l).join("\n")+"\n";
 const ledgerText=oldLedger.text.slice(0,insertAt)+addition+oldLedger.text.slice(insertAt);
 const ledger={identity:H.pin(ledgerText),text:ledgerText};
 const originalObject=JSON.parse(oldLedger.text),newObject=JSON.parse(ledgerText);
 for(const k of Object.keys(originalObject))must(JSON.stringify(originalObject[k])===JSON.stringify(newObject[k]),"Preserve original ledger field "+k);
 const currentMetadata=load("Main31:metadata:correspondence");
 currentMetadata.pairs[0]={role:"ledger",before_identity:oldLedger.identity,after_identity:ledger.identity,complete_before_utf8:oldLedger.text,complete_after_utf8:ledger.text,sequential_utf8_spans:[{label:"Append citation-only aliases and scoped followup without modifying legacy fields",offset_utf8:H.utf8(oldLedger.text.slice(0,insertAt)).length,removed_utf8:"",inserted_utf8:addition,before_identity:oldLedger.identity,after_identity:ledger.identity}],whole_inverse_exact:true};
 const commonPair=(role,before,after)=>{let start=0;while(start<before.text.length&&start<after.text.length&&before.text[start]===after.text[start])start++;while(start>0&&/[\uDC00-\uDFFF]/.test(before.text[start]||""))start--;let n=0;while(n<before.text.length-start&&n<after.text.length-start&&before.text[before.text.length-1-n]===after.text[after.text.length-1-n])n++;const old=before.text.slice(start,before.text.length-n),insert=after.text.slice(start,after.text.length-n);return {role,before_identity:before.identity,after_identity:after.identity,complete_before_utf8:before.text,complete_after_utf8:after.text,sequential_utf8_spans:[{label:"Complete exact correction of the unsealed alias-field draft",offset_utf8:H.utf8(before.text.slice(0,start)).length,removed_utf8:old,inserted_utf8:insert,before_identity:before.identity,after_identity:after.identity}],whole_inverse_exact:true};};
 pairs.push(commonPair("ledger-draft-field-correction",previous,ledger));store("Main31:authored:ledger",ledger);
 const h=load("Main31:authored:history-guide");
 const nh=apply("history-guide-alias-field",h,[{label:"Distinguish citation aliases from unchanged historical prefix mappings",old:"retains 750 exact published document aliases from `original_prefix` to `current_prefix` in `path_mappings`, after the unchanged earlier computation directory mapping.",insert:"retains 750 exact published citation aliases from `original_prefix` to `current_prefix` in `document_aliases`. The historical `path_mappings` array, including the earlier computation directory mapping, stays unchanged."}]);store("Main31:authored:history-guide",nh);
 const hp=currentMetadata.pairs.find(p=>p.role==="history-guide");hp.sequential_utf8_spans.push(...pairs[pairs.length-1].sequential_utf8_spans);hp.after_identity=nh.identity;hp.complete_after_utf8=nh.text;
 currentMetadata.legacy_path_mappings_literal=true;store("Main31:metadata:correspondence",currentMetadata);
 const finding={schema:"p196-main31-historical-coordinate-finding-v1",status:"CORRECTED_IN_UNSEALED_SOURCE_DRAFT",affected_existing_approved_rows:load("Main31:tooling:ledger-preimage-risk"),strict_original_checker:load("Main31:body:e63e2decf8b37a67c6c36fa5c6eefb308b27d6ef").identity,incorrect_draft_ledger:previous.identity,corrected_ledger:ledger.identity,mechanism:"The old checker applies path_mappings before requiring each reviewed entry.current_path to equal before_path. Putting citation aliases into that array changes 115 reviewed coordinates. The correction appends document_aliases instead; all historical fields and the preservation checker remain byte-exact.",original_fixture_methods:4,current_focused_methods:8,actual_python_execution:null,canonical_mutations:0};
 store("Main31:metadata:alias-coordinate-finding",finding);
 store("Main31:metadata:alias-coordinate-correction",{schema:"p196-main31-unsealed-draft-correction-v1",pairs,finding});
 return {pairs:pairs.length,corrected_bodies:{coverage:newCov.identity,fixture:newFixture.identity,ledger:ledger.identity,history:nh.identity},historical_rows_preserved:227,affected_draft_coordinates:115};
};