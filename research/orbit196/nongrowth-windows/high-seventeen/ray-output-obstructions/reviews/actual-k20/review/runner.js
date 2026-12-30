/* Source-only incremental review. Does not run Lean or prior suites. */
function reproduceSevenFourNext(checkerRaw, inputPartsManifestRaw, partsByGitBlob) {
  const C={"bytes":48460,"sha256":"7977f3df8b8a5a7d7d61f84c63d71426936f18c234e3bf4aee1165b77462bc48","git_blob":"08744b302cb19a1cf2cdfc8c7dd854edee56999e"}, I={"bytes":3642022,"sha256":"b1b276bf6768dd82dba4b50f792893fb8642e4b58182232edcc4f98e7b6276d8","git_blob":"4289a22bd4aed972aa5baee2a31ce35fe8af9efa"}, M={"bytes":3487,"sha256":"4a60492d61276dd0cf05345aa2a9d7d3303348b9386bb2700637962f75f28348","git_blob":"abf5b8e4e4d0a7d3e087463f7fe0b9d01b0989d2"}, R={"bytes":200131,"sha256":"c556413f231cd844163bc3a281a86f1bbadad0287f5c36d49446a262f70b6de2","git_blob":"0a30301e3f2bc8565fa6e8e6c409d4902965480f"};
  const engine=new Function(checkerRaw+"\nreturn {review:reviewSevenFourNext,pin:U.pin};")();
  function verify(raw, expected, label) {
    const actual=engine.pin(raw);
    for(const k of ["bytes","sha256","git_blob"]) if(actual[k]!==expected[k]) throw Error("Pin mismatch: "+label+" "+k);
  }
  verify(checkerRaw,C,"checker"); verify(inputPartsManifestRaw,M,"parts manifest");
  const manifest=JSON.parse(inputPartsManifestRaw);
  const parts=manifest.parts.map((p,i)=>{
    if(p.index!==i) throw Error("Part order mismatch");
    const raw=partsByGitBlob[p.git_blob]; if(typeof raw!=="string")throw Error("Missing input part "+i);
    verify(raw,p,"part "+i); return raw;
  });
  const completeInput=parts.join(""); verify(completeInput,I,"complete input");
  const output=JSON.stringify(engine.review(JSON.parse(completeInput)),null,2)+"\n";
  verify(output,R,"complete report");
  return output;
}
