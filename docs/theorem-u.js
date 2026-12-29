(() => {
  const byId = id => document.getElementById(id);
  const size = byId('size');
  const less = byId('less');
  const more = byId('more');
  const ticks = document.querySelectorAll('[data-len]');
  const format = new Intl.NumberFormat('en-US').format;

  function render() {
    const n = size.valueAsNumber;
    const block = 2 ** (n - 2);
    const end = format(3 * block);
    byId('n').value = n;
    less.disabled = n === Number(size.min);
    more.disabled = n === Number(size.max);
    size.setAttribute('aria-valuetext', n + ' nonterminals per grammar');
    for (const tick of ticks) {
      const k = Number(tick.dataset.len);
      tick.textContent = 4 * block <= 999 ? format(k * block) : (k === 1 ? 'B' : k + 'B');
    }
    byId('endpoint').textContent = end;
    byId('explanation').textContent =
      'Both accept ' + format(2 * block) + ' and reject every other length below ' + end +
      '. Only G₂ accepts ' + end + '.';
    byId('scale').textContent = block === 1
      ? 'Each dot represents the next length. G₂ accepts every length from 2 onward.'
      : 'The dots are ' + (4 * block > 999 ? 'B = ' : '') + format(block) +
        ' letters apart. Both grammars reject every length between dots.';
  }

  size.addEventListener('input', render);
  less.addEventListener('click', () => { size.stepDown(); render(); });
  more.addEventListener('click', () => { size.stepUp(); render(); });
  render();
  document.querySelector('.control').hidden = false;

  const links = [...document.querySelectorAll('.rail a')];
  const sections = links.map(link => document.querySelector(link.hash));
  function markSection() {
    let current = -1;
    sections.forEach((section, index) => {
      if (section.getBoundingClientRect().top <= 130) current = index;
    });
    if (window.innerHeight + window.scrollY >= document.documentElement.scrollHeight - 2) {
      current = links.length - 1;
    }
    links.forEach((link, index) => {
      if (index === current) link.setAttribute('aria-current', 'location');
      else link.removeAttribute('aria-current');
    });
  }
  window.addEventListener('scroll', markSection, { passive: true });
  window.addEventListener('resize', markSection);
  markSection();
})();
