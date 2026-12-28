function runPreviousEighteen21Comparison(checkerRaw,inputRaw) {
"use strict";
const I=JSON.parse(inputRaw),{H,U}=new Function(I.utility+"return {H,U};")();
if(H.textPin(checkerRaw).git_blob!=="8347e16d084358cd0ab960850c357a44caf91dc0")throw Error("checker pin");
if(H.textPin(inputRaw).git_blob!=="bf186028b4ab44ed28ad4d24fa5c24df175606ea")throw Error("input pin");
return U.json(new Function(checkerRaw+"return reviewPreviousEighteen21;")()(I));
}
