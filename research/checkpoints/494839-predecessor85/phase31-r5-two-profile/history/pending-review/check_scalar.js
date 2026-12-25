(() => {
  const profiles = [[1,0,3,10,1,1,7,0],[3,1,8,15,0,10,7,0],[5,1,12,10,1,1,7,0],[8,0,17,15,0,10,7,0]];
  const cases = [];
  for (let d=0; d<=1; d++) for (let e=0; e<=1; e++) for (let f=0; f<=1; f++) {
    const F=(4+1)%10+(10+Math.floor((4+d)/10))%10;
    const G=F%10+(F+e)%10;
    const D=G%10+(9+Math.floor((G+f)/10))%10;
    if (F!==5 || G!==10+e || D!==e) throw Error("Scalar identity");
    const compatible=profiles.filter(p=>p[0]===D);
    if (compatible.length && (e!==1 || JSON.stringify(compatible)!==JSON.stringify([profiles[0]]))) throw Error("Profile selection");
    cases.push({d,e,f,F,G,D,compatible});
  }
  return {status:"PASS_SCALAR_FORMULA_ONLY",input_cases:8,compatible_cases:cases.filter(x=>x.compatible.length).length,cases,lean_compilation:false,cap_census:false,source_theorem:"phase27_two_low_initial"};
})()
