function checkPersistentPrefixCurrentCustodySchema(custody) {
  const rows = [
    {name:"custody.status",actual:custody.status,expected:"WHOLE_ORIGINAL_SAVED_BEFORE_PROTOCOL_OBSERVATION"},
    {name:"custody.protocol_not_preparsed",actual:[custody.protocol_headers_parsed,custody.payload_chunks_parsed],expected:[0,0]}
  ];
  return rows.map(row=>({...row,pass:JSON.stringify(row.actual)===JSON.stringify(row.expected)}));
}
