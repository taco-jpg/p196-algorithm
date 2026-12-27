function correctCanonicalBridgeDecodedExportCount(decoded) {
  const actual = Object.keys(decoded.files).length;
  const expected = 21;
  return {name:"decoded_export_count",actual,expected,pass:actual===expected};
}
