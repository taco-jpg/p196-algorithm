function assemble(I){
 const P=JSON.parse(I.firstReport.raw),R=JSON.parse(I.resolutionReport.raw);
 if(P.failures.length!==1||P.failures[0].name!==R.target+" counterexample clause 1"||R.status!=="TARGETED_CERTIFICATE_PASS"||R.checks.some(x=>!x.pass))throw Error("Unresolved comparison");
 const out=JSON.parse(JSON.stringify(P)),oldFailure=out.failures[0];
 out.checks=out.checks.map(c=>c===oldFailure?c:c);
 const index=out.checks.findIndex(c=>c.group===oldFailure.group&&c.name===oldFailure.name);
 if(index<0)throw Error("Original failed check absent");
 out.checks[index]={...out.checks[index],pass:true,evidence:{resolution:I.resolutionReport.pin,method:"Five exact affine combinations with the explicit Nat cut10*rn<=9=>rn=0",initialUnresolvedEvidence:out.checks[index].evidence}};
 out.checks.push(...R.checks.map(c=>({group:"targeted certificate resolution",...c})));
 out.failures=[];out.status="SOURCE_REVIEW_PASS_UNCOMPILED";
 const sc=out.scalarResults.find(x=>x.name===R.target),oldCase=sc.cases[R.caseIndex];
 sc.cases[R.caseIndex]={goal:oldCase.goal,negated:oldCase.negated,pass:true,variables:oldCase.variables,rows:oldCase.rows,certificate:R.certificate,initialAttempt:I.firstReport.pin};
 out.summary={...out.summary,checks:out.checks.length,firstComparisonChecks:P.checks.length,firstComparisonUnresolved:1,sourceComparisonInvocations:1,targetedCertificateInvocations:1,targetedChecks:R.checks.length,targetedSourceAlignedSteps:5,sourceDefectsFound:0,initialComparisonFailed:1,initialComparisonStatus:P.status,resolvedCheckerFailures:1,initialCheckerUnresolvedClauses:1,sourceEdits:0,auditEdits:0,oldProofReplays:0,native:null};
 delete out.summary.certificateNodes;
 out.history={firstReport:I.firstReport.pin,targetedResolutionReport:I.resolutionReport.pin,diagnosis:R.diagnosis,sourceUnchanged:true,auditUnchanged:true,preexecutionReaderAdjustment:I.preexecutionReaderAdjustment};
 out.qualifications.reviewerFailure="First affine elimination left one clause unresolved; no counterexample was produced. A saved targeted five-step certificate resolves only that clause. Other185 passed checks and9 completed scalar clauses are reused without reexecution.";
 return out;
}
