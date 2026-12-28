function runGrowingOneS11FollowingAuthor(R) {
 const {H}=new Function(R.utility+"return {H};")();
 if(H.textPin(R.input).git_blob!==R.input_pin.git_blob)throw Error("input pin");
 if(H.textPin(R.checker).git_blob!==R.checker_pin.git_blob)throw Error("checker pin");
 return new Function(R.checker+"return authorGrowingOneS11Following;")()(JSON.parse(R.input));
}
