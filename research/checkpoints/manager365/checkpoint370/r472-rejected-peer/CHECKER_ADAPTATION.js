{
  "schema": "R472_EXACT_REVIEW_CHECKER_ADAPTATION_V1",
  "base": {
    "bytes": 11753,
    "sha256": "1c6fba2b5d8fd7be7bff12533f0f4bdd3c8d296ebcb246a7abe181e9103ee60c",
    "git_blob": "f6ecf272483ba9a01c651a3e3096b0d6f1722bb7"
  },
  "selected": {
    "bytes": 12216,
    "sha256": "43cacd9e3ecc655919c482ab89cb755a13f4d460d07f3b849b41f595d2392921",
    "git_blob": "9476a9a6effa7b4fb2326f01d9c102c2dd6076f3"
  },
  "spans": [
    {
      "before": "const owner=d.donor_owner,body=get(roles.get(owner)),q=E.apiDecl(body,d.name,owner);",
      "after": "const owner=d.donor_owner.git_blob,body=get(roles.get(owner)),q=E.apiDecl(body,d.name,owner);eq(\"private.donor_identity.\"+d.name,ident(body),d.donor_owner);"
    },
    {
      "before": "eq(\"math.findings\",math.findings,[]);",
      "after": "eq(\"math.finding\",math.findings,[ident(get(\"FINDING\"))]);eq(\"math.objection_status\",math.status,\"OBJECTION_OPEN\");"
    },
    {
      "before": "eq(\"math.status.\"+t.topic,t.status,\"PASS_SOURCE_INSPECTION\");",
      "after": "yes(\"math.status.\"+t.topic,[\"PASS_SOURCE_INSPECTION\",\"PASS_CONDITIONAL_SOURCE_INSPECTION\",\"OBJECTION_OPEN\"].includes(t.status));"
    },
    {
      "before": "eq(\"author.claimed_source\",RR.source,A.source);",
      "after": "eq(\"author.claimed_fresh_source\",RR.fresh_read_records.find(x=>x.role===\"SOURCE\").identity,A.source);"
    },
    {
      "before": "RR.reproduced_report",
      "after": "RR.reproduced"
    },
    {
      "before": "RR.byte_exact",
      "after": "RR.report_bytes_equal"
    },
    {
      "before": "obj(\"DEPENDENCIES\").parent.independent_peer",
      "after": "obj(\"DEPENDENCIES\").parent.qualification"
    },
    {
      "before": "status:failures.length?\"CHANGES_REQUESTED_OR_OBSERVER_REVIEW_REQUIRED\":\"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED\"",
      "after": "status:failures.length?\"STRUCTURAL_OR_OBSERVER_FINDINGS_WITH_SOURCE_OBJECTION\":\"STRUCTURAL_CHECKS_PASS_WITH_SOURCE_OBJECTION_OPEN\""
    },
    {
      "before": "author_evidence:{reported_checks:",
      "after": "mathematical_disposition:{status:math.status,findings:math.findings,conditional_topics:math.topics.filter(x=>x.status===\"PASS_CONDITIONAL_SOURCE_INSPECTION\").map(x=>x.topic)},author_evidence:{reported_checks:"
    }
  ],
  "qualification": "Explicit schema bindings for this author packet; mathematical objection stays a separate blocking disposition even when structural comparisons pass. No missing-field fallback or candidate source edit."
}
