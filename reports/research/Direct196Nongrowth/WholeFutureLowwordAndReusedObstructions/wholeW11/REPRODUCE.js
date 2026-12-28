function reproduceWholeFuture({builderRaw, buildInputRaw, checkerRaw, authorInputRaw}) {
  const input=JSON.parse(authorInputRaw);
  const {H,U}=new Function(input.records.utilities.raw+"return {H,U};")();
  const expected={
    builder:"1f98906b1660e29d5158fbd71edd74254a941336",
    buildInput:"861ff0c9fa893e2da0b7269c16d9d5e62dd371cb",
    checker:"b0cd9726fd37f78bc697cb85901fc0a52cb5fdec",
    authorInput:"552c9c22c818b4c30668a831a688fb14597b15c1"
  };
  for(const[k,raw]of [["builder",builderRaw],["buildInput",buildInputRaw],["checker",checkerRaw],["authorInput",authorInputRaw]])
    if(H.textPin(raw).git_blob!==expected[k])throw Error("input identity "+k);
  const built=new Function("input",builderRaw)(JSON.parse(buildInputRaw));
  const builtRaw=U.json(built);
  if(H.textPin(builtRaw).git_blob!=="39d38458820842f8411640104ef9baa8b238a5f5")throw Error("whole build output");
  const report=new Function("input",checkerRaw)(input),reportRaw=U.json(report);
  if(H.textPin(reportRaw).git_blob!=="fcd30439c418768773825eef1f9a95775e9e9a0f")throw Error("whole author report");
  return {build_output:builtRaw,author_report:reportRaw};
}
