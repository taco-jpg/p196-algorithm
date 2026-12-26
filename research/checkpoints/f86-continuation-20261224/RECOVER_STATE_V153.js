function recover(v151Text, v152ReceiptsText, v153ReceiptsText) {
  const state = JSON.parse(v151Text);
  state.current_checkpoint_version = 152;
  state.latest_v152 = JSON.parse(v152ReceiptsText);
  state.current_checkpoint_version = 153;
  state.latest_v153 = JSON.parse(v153ReceiptsText);
  return JSON.stringify(state, null, 2) + "\n";
}
