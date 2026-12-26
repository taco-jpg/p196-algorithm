function reproduceSeventeenPairAuthorChecks(payload) {
 const facts=JSON.parse(payload["BUILD_FACTS.json"]),spec=JSON.parse(payload["input.json"]),retention=JSON.parse(payload["BASELINE_RETENTION.json"]).files;
 const baseline=Object.fromEntries(Object.entries(retention).map(([path,pin])=>[path,payload[pin.retained_path]]));
 const baseSpec=JSON.parse(baseline["input.json"]),basePrepared=reproduceOffsetPairPreparation(baseline,baseSpec);
 const raw=payload["EXPECTED_PREPARED_CONTROL.json"],bytes=utf8(raw);
 const prepared={control:JSON.parse(raw),raw,pin:{bytes:bytes.length,sha256:sha256(bytes),git_blob:gitBlob(bytes)}};
 return checkSeventeenPairAuthor({files:payload,spec,facts,baseline,retention,authorities:facts.source_review_authorities,
  reviewBlock:payload["SOURCE_REVIEW_VALIDATION_BLOCK.py.txt"],baseSpec,basePrepared,prepared});
}
