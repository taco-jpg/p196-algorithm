function checkEvenZeroTwoGlobals(I){
 const declared=I.globals.text.match(/^[A-Z][A-Z0-9_]*(?=\s*=)/gm)||[];
 const names=[...new Set([...declared,"CURRENT27_COPY_AUTHORITY_PINS","CURRENT27_PROVIDER_SPECS","BAD_ORIGINAL24_AUTHORITY_CATALOG","BAD_ORIGINAL24_SPECS","ROOT_ADMISSION_BEGIN","ROOT_ADMISSION_END","SOURCE_REVIEW_SPEC","TARGET_SPECS","TYPED_DRIVER_SPECS"])];
 const checks=names.map(name=>({name,passed:new RegExp("^"+name+"\\s*=","m").test(I.controller.text)}));
 return {schema:"P196_EVEN_ZERO_TWO_ADDED_GLOBAL_BINDINGS_V1",checks,total:checks.length,passed:checks.filter(x=>x.passed).length,failures:checks.filter(x=>!x.passed),scope:"Every exact reused Bad helper/global declaration and introduced source/authority constant has a top-level binding in the assembled controller. This is not a general Python free-variable proof."};
}