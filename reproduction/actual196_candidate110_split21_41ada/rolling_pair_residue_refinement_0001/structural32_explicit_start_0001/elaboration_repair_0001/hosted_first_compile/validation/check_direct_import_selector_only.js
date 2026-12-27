function checkDirectImportSelectorOnly(source,directImport) {
 const expected=JSON.stringify([directImport]);
 return {id:"executable_current_literal:exact direct import singleton",status:source.includes(expected)?"PASS":"FAIL",actual:source.includes(expected),expected:true,selector:expected,scope:"Only the previously failed quote-style selector; prior 972 passing comparisons are retained without replay."};
}
return checkDirectImportSelectorOnly;
