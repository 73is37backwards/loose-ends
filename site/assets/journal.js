/* Behavior specific to the source notes, code and citations on problem pages. */
// A short reference rail can stay in view. A long one scrolls with the page:
// no trapped wheel, clipped entries or extra keyboard traversal to its links.
const rail = document.querySelector('.details-rail');
if (rail) {
  const details = rail.querySelector('details'), wide = matchMedia('(min-width:1001px)');
  const measure = () => rail.toggleAttribute('data-fits',
    wide.matches && details.open && rail.offsetHeight + 48 <= document.documentElement.clientHeight);
  details.open = wide.matches;
  new ResizeObserver(measure).observe(rail);
  addEventListener('resize', measure);
  measure();
}

// The accessible name stays the action; the separate live region announces
// the outcome. State changes never insert or remove a visible layout box.
const copyAttempts = new WeakMap();
document.addEventListener('click', async event => {
  const button = event.target.closest('.copy-code');
  if (!button) return;
  const block = button.closest('.code-block'), code = block.querySelector('pre code');
  const status = block.querySelector('.copy-status'), attempt = {};
  clearTimeout(copyAttempts.get(button)?.timer);
  copyAttempts.set(button, attempt);
  status.textContent = '';
  let copied = false;
  try { await navigator.clipboard.writeText(code.textContent); copied = true; }
  catch {
    if (copyAttempts.get(button) !== attempt) return;
    const area = document.createElement('textarea');
    area.value = code.textContent; area.readOnly = true;
    area.style.position = 'fixed'; area.style.opacity = '0';
    document.body.append(area); area.select();
    try { copied = document.execCommand('copy'); } catch {}
    area.remove(); button.focus({preventScroll:true});
  }
  if (copyAttempts.get(button) !== attempt) return;
  if (!copied) {
    const selection = window.getSelection(), range = document.createRange();
    range.selectNodeContents(code); selection.removeAllRanges(); selection.addRange(range);
  }
  block.dataset.copy = copied ? 'done' : 'manual';
  status.textContent = copied ? 'Copied' : 'Code selected. Use your copy command.';
  if (copied) attempt.timer = setTimeout(() => {
    delete block.dataset.copy; status.textContent = '';
  }, 2000);
});
