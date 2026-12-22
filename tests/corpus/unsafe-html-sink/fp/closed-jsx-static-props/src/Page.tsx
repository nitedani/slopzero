import logoNew from './logo-new.svg'
import logoOld from './logo-old.svg'

export function Page() {
  return (
    <div>
      <Image src={logoNew} author="alice" />
      <Image src={logoOld} author="bob" />
    </div>
  )
}

function Image({ src, author }: { src: string; author: string }) {
  return (
    <script
      type="application/ld+json"
      dangerouslySetInnerHTML={{
        __html: JSON.stringify({
          '@context': 'https://schema.org/',
          contentUrl: { src },
          creator: { name: author },
        }),
      }}
    />
  )
}
