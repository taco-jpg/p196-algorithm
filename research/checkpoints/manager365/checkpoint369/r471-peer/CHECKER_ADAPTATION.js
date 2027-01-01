{
  "schema": "R471_FOCUSED_CHECKER_SCHEMA_ADAPTATION_V1",
  "before": {
    "bytes": 11753,
    "sha256": "1c6fba2b5d8fd7be7bff12533f0f4bdd3c8d296ebcb246a7abe181e9103ee60c",
    "git_blob": "f6ecf272483ba9a01c651a3e3096b0d6f1722bb7"
  },
  "after": {
    "bytes": 15004,
    "sha256": "d0ee4ff6d25e489c13aaae1322b3d6bc966389b3246dc01fd892e8bfd8e13ff7",
    "git_blob": "0d573d60ea627cae3c355a9875f9b2109b760944"
  },
  "operations": [
    {
      "offset": 9626,
      "before": "eq(\"author.claimed_source\",RR.source,A.source);eq(\"author.claimed_saved_report\",RR.report,ident(get(\"AUTHOR_REPORT\")));eq(\"author.claimed_reproduced_report\",RR.reproduced_report,ident(get(\"AUTHOR_REPORT\")));eq(\"author.claimed_byte_exact\",RR.byte_exact,true);",
      "after": "eq(\"author.claimed_schema\",RR.schema,\"R471_SAVED_CHECKER_REPRODUCTION_V1\");eq(\"author.claimed_saved_report\",RR.report,ident(get(\"AUTHOR_REPORT\")));eq(\"author.claimed_reproduced_report\",RR.reproduced,ident(get(\"AUTHOR_REPORT\")));eq(\"author.claimed_byte_exact\",RR.report_bytes_equal,true);eq(\"author.claimed_counts\",RR.checks,RP.counts);eq(\"author.claimed_inputs_unchanged\",RR.inputs_unchanged,true);"
    },
    {
      "offset": 10489,
      "before": "obj(\"DEPENDENCIES\").parent.independent_peer,C.pending_label",
      "after": "obj(\"DEPENDENCIES\").parent.peer,C.pending_label"
    },
    {
      "offset": 10988,
      "before": " const failures=checks.filter(x=>!x.pass);",
      "after": " const O=obj(\"AUTHOR_DECISION_ORIGINAL\"),DC=obj(\"AUTHOR_DECISION_CORRECTION\"),DS=obj(\"AUTHOR_DECISION\");\n eq(\"decision_history.before\",DC.before,ident(get(\"AUTHOR_DECISION_ORIGINAL\")));eq(\"decision_history.after\",DC.after,ident(get(\"AUTHOR_DECISION\")));eq(\"decision_history.source\",DC.source,A.source);eq(\"decision_history.api\",DC.API,ident(get(\"API\")));\n const expectedOps=[{path:[\"result\",\"theorem\"],before:\"P196.\"+named(C.local).qualified,after:named(C.local).qualified},{path:[\"result\",\"original17\"],before:\"P196.\"+named(C.main).qualified,after:named(C.main).qualified}];\n eq(\"decision_history.exact_operations\",DC.operations,expectedOps);eq(\"decision_history.exact_inverse\",DC.inverse,expectedOps.map(x=>({path:x.path,before:x.after,after:x.before})));\n function fieldPatch(original,ops){const q=JSON.parse(JSON.stringify(original));for(const op of ops){let at=q;for(const k of op.path.slice(0,-1))at=at[k];const last=op.path[op.path.length-1];if(at[last]!==op.before)throw Error(\"metadata inverse preimage\");at[last]=op.after;}return JSON.stringify(q,null,2)+\"\\n\";}\n eq(\"decision_history.forward\",fieldPatch(O,DC.operations),get(\"AUTHOR_DECISION\"));eq(\"decision_history.reverse\",fieldPatch(DS,DC.inverse),get(\"AUTHOR_DECISION_ORIGINAL\"));\n const PH=inv.prepublication_constructor_history;eq(\"constructor_history.original_identity\",ident(PH.before_body),PH.before_identity);eq(\"constructor_history.current_identity\",PH.after_identity,A.source);eq(\"constructor_history.original_status\",PH.before_status,\"COMPUTED_ONLY_NOT_PUBLISHED\");eq(\"constructor_history.spans\",PH.spans.length,4);\n let fwd=PH.before_body;for(const z of [...PH.spans].sort((a,b)=>b.offset-a.offset)){eq(\"constructor_history.preimage.\"+z.branch,fwd.slice(z.offset,z.offset+z.before.length),z.before);fwd=fwd.slice(0,z.offset)+z.after+fwd.slice(z.offset+z.before.length);}eq(\"constructor_history.exact_forward\",fwd,source);\n let delta=0;const adjusted=[...PH.spans].sort((a,b)=>a.offset-b.offset).map(z=>{const t={...z,offset:z.offset+delta};delta+=z.after.length-z.before.length;return t;});let back=source;for(const z of adjusted.reverse()){eq(\"constructor_history.postimage.\"+z.branch,back.slice(z.offset,z.offset+z.after.length),z.after);back=back.slice(0,z.offset)+z.before+back.slice(z.offset+z.after.length);}eq(\"constructor_history.exact_reverse\",back,PH.before_body);\n for(const d of own){const pd=E.apiDecl(PH.before_body,d.name,PH.before_identity.git_blob,d.kind);eq(\"constructor_history.header.\"+d.name,pd.header,d.header);if(d.kind===\"def\")eq(\"constructor_history.definition.\"+d.name,clean(pd.body),d.body);}\n yes(\"scope.no_Q10_positive_predecessor_import\",!/\\baPositive\\b|have earlierB := actual_ng_cell/.test(local.body));\n const recovery=obj(\"AUTHOR_RECOVERY\");eq(\"recovery.source\",recovery.selected_source,A.source);eq(\"recovery.checker\",recovery.saved_checker,ident(get(\"AUTHOR_CHECKER\")));eq(\"recovery.manifest\",recovery.manifest,ident(get(\"AUTHOR_INPUTS\")));eq(\"recovery.first_report\",recovery.first_completed_report,ident(get(\"AUTHOR_REPORT\")));eq(\"recovery.reproduction\",recovery.reproduction,ident(get(\"AUTHOR_REPRODUCTION\")));\n const failures=checks.filter(x=>!x.pass);"
    }
  ],
  "scope": "Reviewer-only exact published metadata schema binding: R471 uses reproduced/report_bytes_equal and parent.peer. Adds whole metadata and four unpublished-constructor history inverse checks. No failed report or candidate/source change; no assumptions are weakened."
}
